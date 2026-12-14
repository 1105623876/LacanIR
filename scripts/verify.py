#!/usr/bin/env python3
"""Verify frozen assemblies and every standalone Lean file under cases/."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess

from pilots import verify_pilot

ROOT = Path(__file__).resolve().parents[1]
VERSION = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]


def compiler(requested):
    local = list((ROOT / ".toolchains").glob(f"lean-{VERSION}-*/bin/lean"))
    command = requested or (str(local[0]) if len(local) == 1 else "lean")
    exe = shutil.which(command)
    if not exe:
        raise SystemExit(f"Cannot find {command}. Install Lean {VERSION} or pass --lean PATH.")
    # Keep elan's proxy name intact, even when the executable is a symlink.
    exe = str(Path(exe).absolute())
    version = subprocess.check_output([exe, "--version"], cwd=ROOT, text=True).strip()
    if not re.search(rf"version {re.escape(VERSION)}(?:,|\s)", version):
        raise SystemExit(f"Expected Lean {VERSION}. Observed: {version}")
    return exe, version


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None


def compile_model(lean, path):
    try:
        x = subprocess.run([lean, "-DwarningAsError=true", "-DautoImplicit=false", str(path)],
                           cwd=ROOT, text=True, capture_output=True, timeout=60)
        messages = (x.stdout + x.stderr).strip()
        ok = x.returncode == 0 and "sorryAx" not in messages
    except subprocess.TimeoutExpired:
        messages, ok = "60 second verification timeout", False
    return {"path": path.relative_to(ROOT).as_posix(), "sha256": sha(path),
            "strict_compile": ok, "diagnostic": messages}


def main():
    cases = {p.name: p for p in sorted((ROOT / "cases").iterdir()) if p.is_dir()}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=cases, help="verify a single case directory")
    parser.add_argument("--lean", help="path to the Lean executable")
    parser.add_argument("--output", type=Path, help="write the non-pilot report for render_notes.py")
    args = parser.parse_args()
    selected = [cases[args.case]] if args.case else list(cases.values())
    if not selected:
        parser.error("no cases found")

    lean, version = compiler(args.lean)
    print(version, flush=True)
    pilots = [case for case in selected if (case / "CHECK.json").is_file()]
    for case in pilots:
        verify_pilot(case, lean)

    def run_case(case):
        models = [compile_model(lean, p) for p in sorted(case.rglob("*.lean"))]
        if case not in pilots:
            if any(case.rglob("*.lean.inc")):
                raise SystemExit(f"{case.name}: missing CHECK.json for Lean fragments")
            if not models:
                raise SystemExit(f"{case.name}: no Lean models found")
        return {"case": case.name, "source_sha256": sha(case / "SOURCE.md"),
                "build_sha256": sha(case / "BUILD.md"), "gap_sha256": sha(case / "GAP.md"),
                "models": models}

    with ThreadPoolExecutor(max_workers=4) as pool:
        data = list(pool.map(run_case, selected))
    if args.output:
        rows = [r for r in data if cases[r["case"]] not in pilots]
        report = {"lean": version, "cases": rows}
        args.output.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n",
                               encoding="utf-8")

    failed = []
    for row in data:
        models = row["models"]
        if models:
            passed = sum(m["strict_compile"] for m in models)
            print(f"{row['case']}: {passed}/{len(models)} standalone files compiled")
            failed.extend(m for m in models if not m["strict_compile"])
    for m in failed:
        print(f"\n{m['path']}\n{m['diagnostic']}")
    if failed:
        raise SystemExit(f"{len(failed)} Lean file(s) failed")
    print(f"Verified {len(selected)} cases, {len(pilots)} assemblies, "
          f"{sum(len(r['models']) for r in data)} standalone files.")


if __name__ == "__main__":
    main()
