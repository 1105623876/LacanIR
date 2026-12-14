"""Check local studies against temporary Lean modules built from the original cases."""
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT / "scripts"))
from verify import compiler

# Short import names for paths which all end in Model.lean.
models = {
    "NotAll": "not-all/interpretations/constructive-kripke",
    "Domain": "a02-masculine-exception/interpretations/domain-and-default",
    "Pairing": "a03-sexual-nonrapport/interpretations/equivariant-pairing",
    "Grid": "a04-four-discourses/interpretations/fixed-grid",
    "Analyst": "a05-analyst-discourse/interpretations/speaker-and-layout",
    "Uses": "a06-half-said-truth/interpretations/nested-use",
    "Signs": "a07-signifier-represents/interpretations/chain-and-roster",
    "Attribution": "c01-subject-supposed-to-know/interpretations/position-and-attribution",
    "Records": "b05-object-cause/interpretations/substitute-first",
    "Release": "c06-borromean/interpretations/directed-release",
}


def original(name):
    if name == "Milan":
        base = ROOT / "cases/capitalist-discourse"
        parts = json.loads((base / "CHECK.json").read_text())["parts"]
        return b"".join((base / p).read_bytes() for p in parts)
    return (ROOT / "cases" / models[name] / "Model.lean").read_bytes()


lean, version = compiler(None)
print(version, flush=True)
studies = sorted(HERE.glob("*.lean"))
if sys.argv[1:]:
    studies = [p for p in studies if p.stem in sys.argv[1:]]
if not studies:
    raise SystemExit("No studies selected")

with TemporaryDirectory() as work:
    flags = [lean, "-DwarningAsError=true", "-DautoImplicit=false"]
    for study in studies:
        print(f"\n{study.name}", flush=True)
        for line in study.read_text().splitlines():
            if not line.startswith("import "):
                continue
            name = line.split()[1]
            src = Path(work) / (name + ".lean")
            if src.exists():
                continue
            src.write_bytes(original(name))
            build = subprocess.run(flags + ["-R", work, "-o", src.with_suffix(".olean"), src],
                                   cwd=ROOT, text=True, stdout=subprocess.PIPE)
            if build.returncode or "sorryAx" in build.stdout:
                raise SystemExit(build.stdout)
        result = subprocess.run(flags + [study], env=dict(os.environ, LEAN_PATH=work),
                                cwd=ROOT, text=True, stdout=subprocess.PIPE)
        print(result.stdout, end="")
        if result.returncode or "sorryAx" in result.stdout:
            raise SystemExit(f"Failed: {study.name}")
print(f"Checked {len(studies)} studies.")
