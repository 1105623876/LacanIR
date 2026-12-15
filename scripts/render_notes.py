#!/usr/bin/env python3
"""Make a stand-alone Markdown casebook from locally verified, reviewed cases."""
import json
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parents[1]
state = json.loads(Path(sys.argv[1]).read_text(encoding="utf-8"))
dest = Path(sys.argv[2])

def remove_local_links(t):
    def sub(m):
        label, link = m.group(1), m.group(2)
        if re.match(r'(https?://|#)', link):
            return m.group(0)
        return label
    return re.sub(r'\[([^\]\n]+)\]\(([^)\s]+)\)', sub, t)

def get_body(path):
    lines = remove_local_links(path.read_text(encoding="utf-8")).strip().splitlines()
    if lines and lines[0].startswith("# "):
        lines = lines[1:]
    return "\n".join(("#"+x if re.match(r'^#{1,5} ',x) else x) for x in lines).strip()

def verified(row):
    return row["source_sha256"] and row["gap_sha256"] and row["models"] and all(
        x["strict_compile"] for x in row["models"])

rows = state["cases"]
good = [row for row in rows if verified(row)]
if not rows or len(good) != len(rows):
    raise SystemExit("There are incomplete cases. Use explicit partial reporting instead.")
reruns = [row["case"] for row in rows if (root/"cases"/row["case"]/"RERUN.md").exists()]
assert all(len(row["models"]) >= 2 for row in rows if row["case"] in reruns)
out = ["# LacanIR｜逐案笔记", "",
       f"{len(rows)} 案附有原文卡、已编译的 Lean 模型和形式化评议。其中 {len(reruns)} 案另有复跑。本册只收录本次报告中的独立案例，三个预实验另见案例索引。",
       "每案先读原文卡，再看审查。反模型否定的是该案写明的推论，并不自动否定原文。", "",
       "## 目录", ""]
for row in rows:
    case = root/"cases"/row["case"]
    key = case.name.split('-')[0].upper()
    title = (case/"SOURCE.md").read_text(encoding="utf-8").splitlines()[0].lstrip("# ").strip()
    title = re.sub(r'^[A-Z][0-9]+\s*[｜|]\s*','',title)
    out.append(f"- [{key}｜{title}](#{key.lower()})" + ("（附复跑）" if row["case"] in reruns else ""))
for row in rows:
    case=root/"cases"/row["case"]
    key=case.name.split('-')[0].upper()
    title=(case/"SOURCE.md").read_text(encoding="utf-8").splitlines()[0].lstrip("# ").strip()
    title=re.sub(r'^[A-Z][0-9]+\s*[｜|]\s*','',title)
    out += ["", f"## {key}", "", f"**{title}**", "", "### 原文与两种读法", "", get_body(case/"SOURCE.md"),
           "", "### 回译与形式化评议", "", get_body(case/"GAP.md")]
    if row["case"] in reruns:
        out += ["", "### 补跑", "", get_body(case/"RERUN.md")]
        second = case / "RERUN-REVIEW.md"
        if second.exists():
            out += ["", "### 补跑独立复核", "", get_body(second)]
    out += ["", f"本案有 {len(row['models'])} 个 Lean 文件通过严格编译。", ""]
dest.write_text("\n".join(out)+"\n",encoding="utf-8")
