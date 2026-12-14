#!/usr/bin/env python3
"""Check frozen proof reconstructions and run Lean 4.36.0."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent
cases = {p.name: p for p in (root / "cases").iterdir()
         if p.is_dir() and (p / "CHECK.json").is_file()}
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--case", choices=sorted(cases))
args = parser.parse_args()

version = subprocess.check_output(["lean", "--version"], text=True, cwd=root)
print(version.strip(), flush=True)
if not re.search(r"version 4\.36\.0(?:,|\s)", version):
    raise SystemExit("The frozen experiment requires Lean 4.36.0")

for name in [args.case] if args.case else sorted(cases):
    case = cases[name]
    spec = json.loads((case / "CHECK.json").read_text(encoding="utf-8"))
    paths = [(case / p).resolve() for p in spec["parts"]]
    if not all(p.is_relative_to(case) and p.is_file() for p in paths):
        raise SystemExit(f"Invalid source layout: {name}")
    source = b"".join(p.read_bytes() for p in paths)
    sha = hashlib.sha256(source).hexdigest()
    if sha != spec["frozen_sha256"]:
        raise SystemExit(f"Frozen source changed: {name}; got {sha}")
    print(f"\n{name}: frozen SHA-256 {sha}", flush=True)

    audit = "".join(f"#print axioms {x}\n" for x in spec["audit"]).encode()
    subprocess.run(["lean", "-DwarningAsError=true", "--stdin"],
                   input=source + b"\n" + audit, cwd=root, check=True)
    if name == "not-all":
        for part in paths:
            if part.suffix == ".lean":
                subprocess.run(["lean", "-DwarningAsError=true",
                                "-DautoImplicit=false", str(part)], cwd=root, check=True)
