# LacanIR

把拉康原文留在案例首页；把每一个试译放在自己的诠释目录；把跨支结论放在比较里。**同一篇原文可以有互相冲突的模型，不把任何一支升级成全仓库的拉康公理。**

- [非全与例外](cases/not-all/README.md)
- [资本主义话语的循环](cases/capitalist-discourse/README.md)
- [没有大他者的大他者](cases/no-meta-guarantor/README.md)

先点案例首页看人话。每支注明新增假设、结论和未做的部分。第一案两支都是独立的 Lean 文件；后两案在各自案例内部共用记号，分支片段和比较证明确按原顺序拼接，不跨案例共享定义。没有编译过的读法明确标为待建模。

## 复现

用 Lean 4.36.0（无需 Mathlib），运行：

```sh
python3 verify.py
python3 verify.py --case not-all
```

核验器先比对拼回源码是否与首轮冻结的 SHA-256 完全相同，再调用 Lean 检查，并打印已知定理的公理依赖。移动目录未改动原证明。开发后续诠释时，先记录变更，另出核验记录，别覆盖旧快照。

## 扩展试验

[21 案索引](OVERNIGHT-INDEX.zh.md) · [总览](OVERNIGHT-SUMMARY.zh.md) · [验证记录](OVERNIGHT-VERIFICATION.json)。用 Lean 4.36.0 在 PATH 上运行 `python3 verify-expansion.py`。
