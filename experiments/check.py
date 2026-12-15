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
    "Punctuation": "b02-retroactive-punctuation/interpretations/public-commitment",
    "Records": "b05-object-cause/interpretations/substitute-first",
    "Release": "c06-borromean/interpretations/directed-release",
}


def original(name):
    pilots = {"Milan": "capitalist-discourse", "OtherSite": "no-meta-guarantor"}
    if name in pilots:
        base = ROOT / "cases" / pilots[name]
        parts = json.loads((base / "CHECK.json").read_text())["parts"]
        return b"".join((base / p).read_bytes() for p in parts)
    return (ROOT / "cases" / models[name] / "Model.lean").read_bytes()


lean, version = compiler(None)
print(version, flush=True)
studies = {}
for path in sorted(HERE.glob("*/*.lean")):
    if path.stem in studies:
        raise SystemExit(f"Duplicate module: {studies[path.stem]} and {path}")
    studies[path.stem] = path
selected = sys.argv[1:] or list(studies)
if not selected or not set(selected) <= studies.keys():
    raise SystemExit(f"Available studies: {', '.join(studies)}")


def build(name, work):
    target = work / (name + ".olean")
    if target.exists():
        return
    if name in studies:
        src = studies[name]
        for line in src.read_text().splitlines():
            if line.startswith("import "):
                build(line.split()[1], work)
        print(f"\n{src.relative_to(HERE)}", flush=True)
    else:
        src = work / (name + ".lean")
        src.write_bytes(original(name))
    cmd = [lean, "-DwarningAsError=true", "-DautoImplicit=false",
           "-R", src.parent, "-o", target, src]
    result = subprocess.run(cmd, env=dict(os.environ, LEAN_PATH=str(work)),
                            cwd=ROOT, text=True, stdout=subprocess.PIPE)
    if name in studies or result.returncode:
        print(result.stdout, end="", flush=True)
    if result.returncode or "sorryAx" in result.stdout:
        raise SystemExit(f"Failed: {name}")


with TemporaryDirectory() as temp:
    for name in selected:
        build(name, Path(temp))
print(f"Checked {len(selected)} studies.")
