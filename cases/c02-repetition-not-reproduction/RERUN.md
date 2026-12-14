# C02 重跑｜把发生顺序和认出顺序拆开

[原文](SOURCE.md) · [首轮差距](GAP.md) · [本支对照](interpretations/trajectory-and-evidence/README.md) · [独立源码](interpretations/trajectory-and-evidence/Model.lean) · [首轮核验](BUILD.md)

首轮反例里只有相邻两对通过检查。新支即便让所有两两检查都通过，仍能构造没有贯穿关口的三行记录。对任意至少两行的有序记录，若每个中间事件至多错过一个关口，相邻各对重合就足以保证全程贯通；该限制并非必要条件。

固定三次已发生的同一记录，先检查 0 号和先检查 1 号，会在不同轮次取得足够证据；结尾取得的资料相同。对任意非空记录，证据足够当且仅当已查见一处贯穿全程的关口。

## 复现

从本案目录执行，PATH 中的 `lean` 为下列版本。源码仅导入 `Init`，末尾逐条执行 `#print axioms`。三条命令退出码均为 0。

```text
$ lean --version
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
$ sha256sum interpretations/trajectory-and-evidence/Model.lean
96c7405f04b8de9a0d20dfeb39fd1c0bff1194182a733a80eb1f0eb83ea49d4b  interpretations/trajectory-and-evidence/Model.lean
$ lean -DwarningAsError=true -DautoImplicit=false interpretations/trajectory-and-evidence/Model.lean
'C02R.propagate' does not depend on any axioms
'C02R.allPairsStillFail' depends on axioms: [propext]
'C02R.sameChronology' does not depend on any axioms
'C02R.idempotent' does not depend on any axioms
'C02R.visibleGate' depends on axioms: [propext]
'C02R.visibleCover' depends on axioms: [propext]
'C02R.unmask' depends on axioms: [propext]
'C02R.exactEvidence' depends on axioms: [propext]
'C02R.recognitionOrder' depends on axioms: [propext]
```

**舍弃的做法。** 把「后来认出」预置成标签没有检验力。新判据量化所有和已见资料相容的记录，允许未查列全空这份反例。

**限制。** 按关口逐列揭示、未查列可任意变化是新增的取证规则。仍未处理关口如何划分，也没有将思与实在的错遇还原成问答日志。
