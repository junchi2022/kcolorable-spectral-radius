#!/usr/bin/env python3
"""Build the development library and audit its theorem dependencies."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
BANNED = (
    r"\b(?:sorry|admit|axiom|native_decide|unsafe)\b",
    r"\b(?:implemented_by|extern|ofReduceBool|ofReduceNat|addDeclWithoutChecking)\b",
    r"debug\.skipKernelTC|debug\.skipKernel|trustLevel|Lean\.ofReduce",
    r"set_option\s+warningAsError\s+false",
)
DECL_RE = re.compile(
    r"(?m)^[ \t]*(?:@\[[^\]]*\]\s*)*(?:(public|private|protected)\s+)?"
    r"(?:theorem|lemma)\s+([\w']+)"
)


def mask_comments(source: str) -> str:
    """Keep line numbers intact, including across nested Lean comments."""
    chars = list(source)
    depth = 0
    pos = 0
    while pos < len(chars):
        if source.startswith("/-", pos):
            depth += 1
            chars[pos:pos+2] = "  "
            pos += 2
        elif depth and source.startswith("-/", pos):
            depth -= 1
            chars[pos:pos+2] = "  "
            pos += 2
        elif not depth and source.startswith("--", pos):
            end = source.find("\n", pos)
            if end == -1:
                end = len(chars)
            chars[pos:end] = " " * (end - pos)
            pos = end
        elif not depth and chars[pos] == '"':
            match = re.match(r'"(?:\\.|[^"\\])*"', source[pos:])
            pos += len(match[0]) if match else 1
        else:
            if depth and chars[pos] != "\n":
                chars[pos] = " "
            pos += 1
    return "".join(chars)


def save_json(path: Path, data: object) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def lean_sources() -> list[Path]:
    return sorted((ROOT / "KColorable").rglob("*.lean")) + [ROOT / "KColorable.lean", ROOT / "Solution.lean"]


def static_audit() -> dict:
    failures: list[str] = []
    names: list[str] = []
    private = []
    for path in lean_sources():
        text = mask_comments(path.read_text(encoding="utf-8"))
        relative = path.relative_to(ROOT).as_posix()
        for pattern in BANNED:
            for match in re.finditer(pattern, text):
                line = text.count("\n", 0, match.start()) + 1
                failures.append(f"{relative}:{line}: disallowed token {match.group(0)!r}")
        if DECL_RE.search(text):
            if not re.search(r"(?m)^namespace KColorable\s*$", text):
                failures.append(f"{relative}: expected the single KColorable namespace")
            for match in DECL_RE.finditer(text):
                if match.group(1) == "private":
                    private.append(relative + ":" + match.group(2))
                else:
                    names.append("KColorable." + match.group(2))
    expected = set(json.loads((ROOT / "docs/exported_theorems.json").read_text()))
    if expected != set(names):
        failures.append(f"Exported theorem inventory changed: {sorted(expected ^ set(names))}")
    if len(names) != len(set(names)):
        failures.append("Duplicate theorem names detected.")
    if not names:
        failures.append("No proof declarations found; an empty build is not a proof audit.")
    report = {
        "check": "static_source_screen_only",
        "lean_compilation": "not_performed_by_this_check",
        "file_count": len(lean_sources()),
        "theorem_source_count": len(names),
        "theorems": names,
        "private_helpers_checked_via_dependents": private,
        "failures": failures,
        "result": "fail" if failures else "pass_static_only",
    }
    save_json(ROOT / "verification/static_audit.json", report)
    return report


def check_contract() -> None:
    contract = json.loads((ROOT / "docs/definition_contract.json").read_text(encoding="utf-8"))
    for relative, expected in contract["sha256"].items():
        path = ROOT / relative
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
        if actual != expected:
            raise RuntimeError(
                f"Mathematical definition contract changed: {relative}. "
                "Review its agreement with the paper before explicitly updating the contract."
            )


def run_logged(command: list[str], path: Path, timeout: int = 1800) -> str:
    path.parent.mkdir(parents=True, exist_ok=True)
    completed = subprocess.run(
        command, cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        text=True, encoding="utf-8", errors="replace", timeout=timeout, check=False,
    )
    path.write_text("$ " + " ".join(command) + "\n" + completed.stdout +
                    f"\nEXIT_CODE={completed.returncode}\n", encoding="utf-8")
    print(completed.stdout, end="")
    if completed.returncode:
        raise RuntimeError(f"Command failed ({completed.returncode}); see {path.relative_to(ROOT)}")
    return completed.stdout


def parse_axioms(output: str, expected_names: list[str]) -> dict[str, list[str]]:
    dependencies: dict[str, list[str]] = {}
    for name, content in re.findall(
        r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", output, re.DOTALL
    ):
        dependencies[name] = [item.strip() for item in content.split(",") if item.strip()]
    for name in re.findall(r"'([^']+)'\s+does not depend on any axioms", output):
        dependencies[name] = []
    missing = sorted(set(expected_names) - dependencies.keys())
    if missing:
        raise RuntimeError(f"Missing axiom-audit output for: {', '.join(missing)}")
    for name in expected_names:
        extra = set(dependencies[name]) - ALLOWED_AXIOMS
        if extra:
            raise RuntimeError(f"Unexpected axioms for {name}: {sorted(extra)}")
    return {name: dependencies[name] for name in expected_names}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--static-only", action="store_true")
    args = parser.parse_args()
    report: dict = {"scope": "all_exported_solution_theorems", "main_theorem_verified": False}
    try:
        screen = static_audit()
        if screen["failures"]:
            raise RuntimeError("\n".join(screen["failures"]))
        check_contract()
        if args.static_only:
            print("Static source checks passed. This is NOT Lean verification.")
            return 0
        if shutil.which("lake") is None:
            raise RuntimeError("Lake is not installed. No Lean proofs have been checked.")
        run_logged(["lake", "env", "lean", "--version"], ROOT / "verification/lean_version.txt")
        run_logged(["lake", "build"], ROOT / "verification/library_build.log")
        audit_file = ROOT / ".lake/LocalAxiomAudit.lean"
        audit_file.parent.mkdir(parents=True, exist_ok=True)
        audit_file.write_text(
            "module\nimport KColorable\nimport Solution\n\n" + "\n".join(
                f"#print axioms {name}" for name in screen["theorems"]
            ) + "\n", encoding="utf-8",
        )
        output = run_logged(
            ["lake", "env", "lean", "-DwarningAsError=true", str(audit_file)],
            ROOT / "verification/fragment_axioms.log",
        )
        dependencies = parse_axioms(output, screen["theorems"])
        report.update(result="passed_fragment_build_and_axiom_audit", axioms=dependencies)
        print("All exported proof declarations passed the axiom audit. check_main.py checks the exact headline type.")
        return 0
    except (RuntimeError, OSError, subprocess.TimeoutExpired) as error:
        report.update(result="not_verified", reason=str(error))
        print(f"NOT VERIFIED: {error}", file=sys.stderr)
        return 2
    finally:
        if not args.static_only:
            save_json(ROOT / "verification/fragment_audit.json", report)


if __name__ == "__main__":
    raise SystemExit(main())
