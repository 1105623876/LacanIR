# C05 核验记录

从本案目录执行，PATH 中的 `lean` 为下列版本。源码仅导入 `Init`，末尾逐条执行 `#print axioms`。三条命令退出码均为 0。

```text
$ lean --version
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
$ sha256sum interpretations/entry-and-return/Model.lean
75e21046a512c89eaea0fcd2d2281f6fe9344ff8b6ee490e2bc8c05253341531  interpretations/entry-and-return/Model.lean
$ lean -DwarningAsError=true -DautoImplicit=false interpretations/entry-and-return/Model.lean
'C05.stepPreserves' depends on axioms: [propext]
'C05.archive' depends on axioms: [propext]
'C05.denialNeedsEntry' depends on axioms: [propext]
'C05.entrySplit' depends on axioms: [propext]
'C05.recovery' depends on axioms: [propext]
'C05.sameAbsence' depends on axioms: [propext]
'C05.absenceFails' depends on axioms: [propext]
'C05.noReturnFromLog' depends on axioms: [propext]
```

**舍弃的做法。** 只留一条遗忘程度轴，或把「没入列」自动写成「已经在列外出现」，都会让本应独立检验的差别消失。保留完整登记而删去回返标记，后一推断即失败。

**限制。** 登记操作是一种解释次序，记录只涉及同一项。区分两种样式的充要条件限定在已知二选一的材料中。没有从缺项倒推个人结构。
