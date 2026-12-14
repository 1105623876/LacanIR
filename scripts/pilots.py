"""Reconstruct the pilots in their original source order and audit named proofs."""
import hashlib
import json
import subprocess


def verify_pilot(case, lean):
    spec = json.loads((case / "CHECK.json").read_text(encoding="utf-8"))
    paths = [(case / p).resolve() for p in spec["parts"]]
    if not paths or not all(p.is_relative_to(case) and p.is_file() for p in paths):
        raise SystemExit(f"Invalid source layout: {case.name}")
    unused = set(case.rglob("*.lean.inc")).difference(paths)
    if unused:
        raise SystemExit(f"Fragments missing from CHECK.json: {sorted(unused)}")

    source = b"".join(p.read_bytes() for p in paths)
    sha = hashlib.sha256(source).hexdigest()
    if sha != spec["frozen_sha256"]:
        raise SystemExit(f"Frozen source changed: {case.name}; got {sha}")
    print(f"\n{case.name}: frozen SHA-256 {sha}", flush=True)
    audit = "".join(f"#print axioms {x}\n" for x in spec["audit"]).encode()
    result = subprocess.run([lean, "-DwarningAsError=true", "--stdin"],
                            input=source + b"\n" + audit, cwd=case, stdout=subprocess.PIPE)
    output = result.stdout.decode()
    print(output, end="", flush=True)
    if result.returncode or "sorryAx" in output:
        raise SystemExit(f"Pilot verification failed: {case.name}")
