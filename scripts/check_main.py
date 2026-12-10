#!/usr/bin/env python3
"""Refuse full certification until the exact, unconditional paper theorem is proved."""
from __future__ import annotations

import argparse
import shutil
import subprocess
import sys
from pathlib import Path

from audit import ROOT, check_contract, parse_axioms, run_logged, save_json, static_audit

MAIN = ROOT / "KColorable/MainTheorem.lean"
THEOREM = "KColorable.main_theorem"


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--preflight", action="store_true")
    args = parser.parse_args()
    report: dict = {"main_theorem_verified": False, "target": "KColorable.MainStatement"}
    try:
        if not MAIN.exists():
            raise RuntimeError(
                "Full formalization is unfinished: KColorable/MainTheorem.lean is absent. "
                "MainStatement is only a proposition, NOT a proof. "
                "This failure must not be hidden with continue-on-error."
            )
        check_contract()
        screen = static_audit()
        if screen["failures"]:
            raise RuntimeError("\n".join(screen["failures"]))
        if THEOREM not in screen["theorems"]:
            raise RuntimeError(f"Missing theorem declaration: {THEOREM}")
        if args.preflight:
            report.update(result="preflight_only_not_certified")
            print("The main theorem file exists. Lean checking is still required.")
            return 0
        if shutil.which("lake") is None:
            raise RuntimeError("Lake is not installed; the main theorem has not been checked.")
        run_logged(["lake", "build", "Solution"],
                   ROOT / "verification/main_build.log")
        check_file = ROOT / ".lake/ExactPaperTheoremCheck.lean"
        check_file.parent.mkdir(parents=True, exist_ok=True)
        check_file.write_text(
            "module\nimport Solution\n"
            "import KColorable.MainStatement\n\n"
            "example : KColorable.MainStatement := KColorable.main_theorem\n\n"
            f"#print axioms {THEOREM}\n", encoding="utf-8",
        )
        output = run_logged(
            ["lake", "env", "lean", "-DwarningAsError=true", str(check_file)],
            ROOT / "verification/main_exact_type_and_axioms.log",
        )
        dependencies = parse_axioms(output, [THEOREM])
        report.update(result="passed_exact_main_type_and_axiom_audit",
                      main_theorem_verified=True, axioms=dependencies)
        print("The exact MainStatement passed Lean checking and the configured axiom audit.")
        return 0
    except (RuntimeError, OSError, subprocess.TimeoutExpired) as error:
        report.update(result="incomplete_or_unverified", reason=str(error))
        print(f"FULL VERIFICATION FAILED: {error}", file=sys.stderr)
        return 2
    finally:
        save_json(ROOT / "verification/main_audit.json", report)


if __name__ == "__main__":
    raise SystemExit(main())
