# C06 核验记录

从本案目录执行，PATH 中的 `lean` 为下列版本。源码仅导入 `Init`，末尾逐条执行 `#print axioms`。三条命令退出码均为 0。

```text
$ lean --version
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
$ sha256sum interpretations/surviving-bonds/Model.lean
8dfe41cf626944b772d0935cb378cc8eebaf50ec2528e8c79bb82a2fa672ed44  interpretations/surviving-bonds/Model.lean
$ lean -DwarningAsError=true -DautoImplicit=false interpretations/surviving-bonds/Model.lean
'C06.afterCut' does not depend on any axioms
'C06.persists' does not depend on any axioms
'C06.cannotSeeTriple' depends on axioms: [propext]
'C06.discardTriples' depends on axioms: [propext]
'C06.exactCriterion' depends on axioms: [propext]
'C06.allFreeCounterexample' depends on axioms: [propext]
'C06.oneCutInsufficient' does not depend on any axioms
```

**舍弃的做法。** 直接填四个相互独立的布尔格，只能展示任意改写末栏。这里从二元或三元约束的支持集合导出四项，因而还能证明什么时候前三栏确实足够。

**限制。** 模型预设约束在所需部件齐全时始终有效。组合观察表不是结或链环不变量，不能由此验证任意空间嵌入的几何性质。
