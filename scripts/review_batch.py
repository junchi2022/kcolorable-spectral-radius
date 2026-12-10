"""Audit the local Lean project once and package the successful result for review."""
from __future__ import annotations

import hashlib
import json
import re
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile

ROOT = Path(__file__).resolve().parents[1]


def inputs() -> list[Path]:
    files = [ROOT / name for name in (
        "KColorable.lean", "lakefile.lean", "lean-toolchain", "lake-manifest.json",
        "scripts/audit.py", "scripts/check_main.py", "scripts/review_batch.py",
        "docs/paper_numbering_zh.md", "docs/definition_contract.json", "docs/exported_theorems.json", "Challenge.lean",
        "Solution.lean", "comparator.json", "formalization.yaml", "LICENSE", "README.md",
        "STATUS.json", ".github/workflows/ci.yml", ".gitattributes", ".gitignore",
    )]
    return files + sorted((ROOT / "KColorable").rglob("*.lean"))


def read_report(name: str) -> dict:
    return json.loads((ROOT / "verification" / name).read_text(encoding="utf-8"))


def run_check(script: str) -> int:
    return subprocess.run(
        [sys.executable, "-X", "utf8", str(ROOT / "scripts" / script)], cwd=ROOT,
        check=False,
    ).returncode


def main() -> int:
    initial = {p: p.read_bytes() for p in inputs() if p.is_file()}
    status = run_check("audit.py")
    if status:
        return status
    report = read_report("fragment_audit.json")
    if report.get("result") != "passed_fragment_build_and_axiom_audit":
        raise RuntimeError("Missing successful fragment audit.")
    declarations = report["axioms"]
    main_checked = (ROOT / "KColorable/MainTheorem.lean").is_file()
    logs = ["fragment_audit.json", "fragment_axioms.log", "lean_version.txt",
            "static_audit.json", "library_build.log"]
    if main_checked:
        status = run_check("check_main.py")
        if status:
            return status
        exact = read_report("main_audit.json")
        if exact.get("result") != "passed_exact_main_type_and_axiom_audit" or not exact.get("main_theorem_verified"):
            raise RuntimeError("Missing successful exact main-theorem audit.")
        logs += ["main_audit.json", "main_build.log", "main_exact_type_and_axioms.log"]

    # Lake can create the dependency manifest during the first build.
    files = {p: p.read_bytes() for p in inputs()}
    manifest = ROOT / "lake-manifest.json"
    if any(files.get(p) != data for p, data in initial.items()) or (files.keys() - initial.keys()) - {manifest}:
        raise RuntimeError("Project sources changed during the audit. Run the check again.")
    kind = "main_verified" if main_checked else "verified_fragments"
    stamp = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
    output = ROOT / f"lean_review_{kind}_{stamp}.zip"
    conclusion = (
        "主定理已通过完整命题类型检查和公理审计。"
        if main_checked else "本次验证覆盖下列定理。论文主定理1.3及已有的三阶情形尚待完整类型检查和公理审计。"
    )
    numbering = files[ROOT / "docs/paper_numbering_zh.md"].decode("utf-8")
    if main_checked:
        names = re.findall(r"`([a-zA-Z_][a-zA-Z_0-9]*)`", numbering)
        missing = sorted(name for name in names if "KColorable." + name not in declarations)
        if missing:
            raise RuntimeError(f"Unaudited declarations in paper numbering table: {missing}")
    note = (
        f"# 可染色超图谱半径论文的Lean验证记录\n\n{conclusion}\n\n"
        f"本次在Lean中编译并逐条检查公理依赖的工程声明数为{len(declarations)}。"
        "完整名单及每条声明的公理依赖见verification/fragment_audit.json。\n\n"
        + ("完整命题的定义见KColorable/MainStatement.lean。"
           "逐项核对命题类型与公理依赖的记录见verification/main_exact_type_and_axioms.log。"
           "完整层比较使用逐对调整和生成多项式的系数比较，引理4.6的幂和比较使用有限插值。\n\n"
           if main_checked else "")
        + "## 论文与本次主要声明的对应\n\n" + numbering + "\n\n"
        "## 复核方法\n\n在解压后的工程根目录使用lean-toolchain指定的Lean版本。"
        "运行以下命令以取得依赖缓存并复核源码。\n\n"
        "```powershell\nlake exe cache get\npython -X utf8 .\\scripts\\audit.py\n```\n\n"
        "主定理的独立验收命令为`python -X utf8 .\\scripts\\check_main.py`。"
        "它核对定理的完整类型与传递公理依赖。\n"
    )
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        archive = Path(tmp) / output.name
        with ZipFile(archive, "w", ZIP_DEFLATED) as z:
            for p, data in files.items():
                z.writestr(p.relative_to(ROOT).as_posix(), data)
            for log in logs:
                z.write(ROOT / "verification" / log, "verification/" + log)
            for evidence in ("definition-comparison.log", "policy-check.log", "comparator-windows.log",
                             "dependency-revisions.log", "windows-kernel.log",
                             "clean-reproduction.log"):
                path = ROOT / "verification" / evidence
                if path.is_file():
                    z.write(path, "verification/" + evidence)
            z.writestr("verification/proof_inventory.md", note)
            z.writestr("source_sha256.json", json.dumps(
                {p.relative_to(ROOT).as_posix(): hashlib.sha256(data).hexdigest()
                 for p, data in files.items()}, indent=2,
            ) + "\n")
        with ZipFile(archive) as z:
            if z.testzip() is not None:
                raise RuntimeError("Archive integrity check failed.")
        archive.replace(output)
    with ZipFile(output) as archive:
        (ROOT / "source_sha256.json").write_bytes(archive.read("source_sha256.json"))
    print(f"Review archive: {output}", flush=True)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, RuntimeError, ValueError, KeyError) as error:
        print(f"Review package error: {error}", file=sys.stderr)
        sys.exit(2)
