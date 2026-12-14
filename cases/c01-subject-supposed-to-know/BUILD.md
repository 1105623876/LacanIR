# C01 核验记录

从本案目录执行，PATH 中的 `lean` 为下列版本。源码仅导入 `Init`，末尾逐条执行 `#print axioms`。三条命令退出码均为 0。

```text
$ lean --version
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
$ sha256sum interpretations/position-and-attribution/Model.lean
02509b81c6f7eb48d058881cb1d273fdc395d77a7cacb69bf7f9419f59e1877b  interpretations/position-and-attribution/Model.lean
$ lean -DwarningAsError=true -DautoImplicit=false interpretations/position-and-attribution/Model.lean
'C01.singleOffer' does not depend on any axioms
'C01.noEndorsementReader' does not depend on any axioms
'C01.bounded' depends on axioms: [propext]
'C01.noHitReader' depends on axioms: [propext]
'C01.outsideFixed' depends on axioms: [propext]
'C01.threeRecords' depends on axioms: [propext]
'C01.overlapVariable' depends on axioms: [propext]
```

**舍弃的做法。** 把「知道」写成可以随意翻转的布尔量，只会得到设定好的分离。这里要求从实际答复和同一条链计算交集，并把答复长度固定为一。

**限制。** 位置是输入，链非空且有限，编号可无限取新。没有对移情的成立、当事人的心理状态或专业知识下判断。
