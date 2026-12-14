#!/usr/bin/env python3
"""Independently compile the new standalone Lean cases and record evidence."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess

root = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--lean", default="lean")
parser.add_argument("--output", type=Path)
args = parser.parse_args()
exe = shutil.which(args.lean)
if not exe:
    raise SystemExit(f"Lean not executable: {args.lean}")
exe = str(Path(exe).resolve())

version = subprocess.check_output([exe, "--version"], cwd=root, text=True).strip()
if "version 4.36.0," not in version:
    raise SystemExit(f"Use Lean 4.36.0. Observed: {version}")

cases = sorted(p for p in (root / "cases").iterdir()
               if p.is_dir() and re.fullmatch(r"[a-z][0-9]{2}-.+", p.name))

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None

def run_case(case):
    models = sorted(case.glob("interpretations/*/*.lean"))
    results = []
    for p in models:
        try:
            x = subprocess.run([exe, "-DwarningAsError=true", "-DautoImplicit=false", str(p)],
                               cwd=case, text=True, capture_output=True, timeout=60)
            messages = (x.stdout + x.stderr).strip()
            ok = x.returncode == 0 and "sorryAx" not in messages
        except subprocess.TimeoutExpired:
            messages, ok = "60 second verification timeout", False
        results.append({"path": p.relative_to(root).as_posix(), "sha256": sha(p),
                        "strict_compile": ok, "diagnostic": messages})
    return {"case": case.name, "source_sha256": sha(case / "SOURCE.md"),
            "build_sha256": sha(case / "BUILD.md"), "gap_sha256": sha(case / "GAP.md"),
            "models": results}

with ThreadPoolExecutor(max_workers=4) as pool:
    data = list(pool.map(run_case, cases))
report = {"lean": version, "cases": data}
if args.output:
    args.output.write_text(json.dumps(report, ensure_ascii=False, indent=2)+"\n")
for row in data:
    models = row["models"]
    print(row["case"], "source" if row["source_sha256"] else "NO SOURCE",
          f"{sum(m['strict_compile'] for m in models)}/{len(models)} compiled",
          "gap" if row["gap_sha256"] else "no gap yet")
raise SystemExit(int(any(not m["strict_compile"] for r in data for m in r["models"])))
