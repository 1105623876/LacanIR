# C07 核验记录

从本案目录执行，PATH 中的 `lean` 为下列版本。源码仅导入 `Init`，末尾逐条执行 `#print axioms`。三条命令退出码均为 0。

```text
$ lean --version
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
$ sha256sum interpretations/exchange-of-roles/Model.lean
b3d1221eb057d63c673427c1c44afa92db8a281a425f547c98ed8a18aa7ded50  interpretations/exchange-of-roles/Model.lean
$ lean -DwarningAsError=true -DautoImplicit=false interpretations/exchange-of-roles/Model.lean
'C07.twice' does not depend on any axioms
'C07.reflRoles' does not depend on any axioms
'C07.preservesExchange' does not depend on any axioms
'C07.differentSymmetries' depends on axioms: [propext]
'C07.incompatible' depends on axioms: [propext]
'C07.incompatibleRev' depends on axioms: [propext]
'C07.everyRepairRetains' does not depend on any axioms
'C07.twoClasses' depends on axioms: [propext]
'C07.scopeCriterion' depends on axioms: [propext]
'C07.alternatives' depends on axioms: [propext]
'C07.erasingDirection' does not depend on any axioms
```

**舍弃的做法。** 位置编号不同，不代表结果不同。允许交换角色名称后，两个异位落在同一类。进一步擦掉方向，三种修补都留下相同的无向资料。

**限制。** 所用单向和双向关系是对图示差别的输入判读，并非由图计算得到。比较的是这些组合关系，不是结不变量或空间同痕。
