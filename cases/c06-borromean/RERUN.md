# C06 重跑｜只准两两等待，也能三件相牵

[原文](SOURCE.md) · [首轮差距](GAP.md) · [本支对照](interpretations/directed-release/README.md) · [独立源码](interpretations/directed-release/Model.lean) · [首轮核验](BUILD.md)

首轮明设三件约束；新支只留有方向的两件等待，按是否存在合法拆尽次序判定自由。删去一件是外部干预，不要求被删者原先可以合法先走。

**穷尽六条候选边的 64 种配置，恰有两种符合四栏要求：两个方向的三循环。** 三次试删只看得出各对是否互等，看不出单向等待。故二元观察确实不足，却不代表非得假定原始三元机制。

## 复现

从本案目录执行，PATH 中的 `lean` 为下列版本。源码仅导入 `Init`，末尾逐条执行 `#print axioms`。三条命令退出码均为 0。

```text
$ lean --version
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
$ sha256sum interpretations/directed-release/Model.lean
d5b885294dac2635ca29e904cba59f35a4206b0bd9840f0a7aca1cc88ecfee66  interpretations/directed-release/Model.lean
$ lean -DwarningAsError=true -DautoImplicit=false interpretations/directed-release/Model.lean
'C06R.fullOrders' depends on axioms: [propext]
'C06R.forcedOrders' depends on axioms: [propext]
'C06R.freeIff' depends on axioms: [propext, Quot.sound]
'C06R.whatPairsSee' depends on axioms: [propext]
'C06R.blockedButReleasable' depends on axioms: [propext]
'C06R.afterBlue' depends on axioms: [propext]
'C06R.sameProjection' depends on axioms: [propext]
'C06R.noReader' depends on axioms: [propext]
'C06R.mutualFailure' depends on axioms: [propext]
'C06R.all64' depends on axioms: [propext]
```

**舍弃的做法。** 只试单向循环会遗漏「是否另有别的构型」的问题；不加区分地把强取一步当成可走一步则会误算整体。现在逐项校验候选次序完整性、双向互等反例和全部配置。

**限制。** 组合调度判据，不是结或链环不变量。64 种只涵盖三件、没有自环、固定二元等待的全部情形。freeIff 使用 Init 的 List.any_eq_true，它用到 Lean 内建的商类型健全性 Quot.sound；分类定理本身仅依赖 propext。
