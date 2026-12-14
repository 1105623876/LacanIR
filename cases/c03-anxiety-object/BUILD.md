# C03 核验记录

从本案目录执行，PATH 中的 `lean` 为下列版本。源码仅导入 `Init`，末尾逐条执行 `#print axioms`。三条命令退出码均为 0。

```text
$ lean --version
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
$ sha256sum interpretations/observable-witness/Model.lean
8a73ae684036b7112de4aedbe286613feeb06edf707977eb643beb9caf5a9579  interpretations/observable-witness/Model.lean
$ lean -DwarningAsError=true -DautoImplicit=false interpretations/observable-witness/Model.lean
'C03.finer' does not depend on any axioms
'C03.collision' does not depend on any axioms
'C03.oneInEveryWorld' does not depend on any axioms
'C03.exactClue' does not depend on any axioms
'C03.beforeAndAfter' does not depend on any axioms
'C03.irrelevantDetail' does not depend on any axioms
'C03.distinctRelations' does not depend on any axioms
```

**舍弃的做法。** 给每个世界单独选答案，会让答题者偷看世界。故把唯一允许的自变量限制为线索。四行天气例同时否定「多一条信息就够了」。

**限制。** 精确充要条件限于答案互斥的两种情形，要求能判等线索。关联和目标不相同只是一种反模型，不是关于焦虑或恐惧的普遍断言。
