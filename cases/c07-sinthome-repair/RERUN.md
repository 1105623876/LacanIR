# C07 重跑｜原位与异位分开，只保证至少两类

[原文](SOURCE.md) · [首轮差距](GAP.md) · [本支对照](interpretations/roles-without-a-table/README.md) · [独立源码](interpretations/roles-without-a-table/Model.lean) · [首轮核验](BUILD.md)

不再把两种异位修补预填成同一份关系。只要求三处都保留跨角色关系、原位不可互换、两个异位各自可互换。这样原位必与每个异位分开；两个异位却仍有可能互不等价。

**在两角色模型中，恰两类当且仅当两个异位对有无自环给出相同答案。** 只给第二个异位加两个自环，就有合格的三类反例。若额外禁止自环，可以保证恰两类；规定两者都有自环也行。

## 复现

从本案目录执行，PATH 中的 `lean` 为下列版本。源码仅导入 `Init`，末尾逐条执行 `#print axioms`。三条命令退出码均为 0。

```text
$ lean --version
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
$ sha256sum interpretations/roles-without-a-table/Model.lean
d4b35c7ffb79c7ef5068bf438bc770588b44fdbe24dd2caad5489c472fc670cb  interpretations/roles-without-a-table/Model.lean
$ lean -DwarningAsError=true -DautoImplicit=false interpretations/roles-without-a-table/Model.lean
'C07R.undo' does not depend on any axioms
'C07R.identity' does not depend on any axioms
'C07R.reverse' does not depend on any axioms
'C07R.compose' does not depend on any axioms
'C07R.exchangePreserved' does not depend on any axioms
'C07R.loopPreserved' does not depend on any axioms
'C07R.crossEdges' does not depend on any axioms
'C07R.diagonal' does not depend on any axioms
'C07R.equivalentIff' does not depend on any axioms
'C07R.lowerBound' does not depend on any axioms
'C07R.exactCount' does not depend on any axioms
'C07R.noLoopsSuffice' does not depend on any axioms
'C07R.fitsReading' does not depend on any axioms
'C07R.threeClasses' does not depend on any axioms
```

**舍弃的做法。** 首轮直接令两个异位报告相同，提前消除了待检验的差别。现在先在任意关系上证明改名保留互换性和自环，再独立构造三类反例。

**限制。** 自环指有序关系中的对角项。两角色、二元关系、按改名等价都是模型选择，空间绳圈不由此分类，结果不是结不变量。
