# C02 核验记录

从本案目录执行，PATH 中的 `lean` 为下列版本。源码仅导入 `Init`，末尾逐条执行 `#print axioms`。三条命令退出码均为 0。

```text
$ lean --version
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
$ sha256sum interpretations/unanswered-turns/Model.lean
e8860733af3f2d008007c0ddd2a2f96dfe40d2fa32a9bd8664f1a94163b7d4de  interpretations/unanswered-turns/Model.lean
$ lean -DwarningAsError=true -DautoImplicit=false interpretations/unanswered-turns/Model.lean
'C02.unrelated' does not depend on any axioms
'C02.differentSurface' does not depend on any axioms
'C02.recited' does not depend on any axioms
'C02.both' does not depend on any axioms
'C02.closingChangesResult' does not depend on any axioms
'C02.noSurfaceReader' does not depend on any axioms
'C02.driftingGate' does not depend on any axioms
```

**舍弃的做法。** 按事件编号不同就宣布「重复不是再现」，对每种情形都会给出同样答案。相邻两次各共享一处错失，也不足以认定三次有共同错失；driftingGate 给出反例。

**限制。** 表面只取媒介和指定语句，不含整次交往的逐字稿；关口来自额外标注。这里只检验一种位置读法，不声称给出拉康所说的重复的充分条件。
