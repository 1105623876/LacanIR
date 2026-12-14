# Lean 核验记录

[证明文件](Model.lean) · [本支说明](README.md) · [对应原文](../../SOURCE.md)

`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`

从仓库根目录运行（文件末尾已含 `#print axioms`）：

```sh
lean -DwarningAsError=true -DautoImplicit=false cases/b03-need-demand-desire/interpretations/reversed-offers/Model.lean
sha256sum cases/b03-need-demand-desire/interpretations/reversed-offers/Model.lean cases/b03-need-demand-desire/SOURCE.md
```

退出码：**0**。只用 Lean 自带的 Init。对应 SHA-256：

```text
784a1a003569e4a8d03dc2076ab6a5ba95e55c8557a5f22e27ef83d579ec7f3f  cases/b03-need-demand-desire/interpretations/reversed-offers/Model.lean
e78584720eae374db19c7ac723557a19b31ed2ef9d83543918081ee0088fdc68  cases/b03-need-demand-desire/SOURCE.md
```

公理依赖（Lean 原样输出）：

```text
'OfferB03.supplyDoesNotSettle' does not depend on any axioms
'OfferB03.oneTrialAlwaysFits' does not depend on any axioms
'OfferB03.exactCriterion' depends on axioms: [propext]
'OfferB03.whatCoarseningCosts' depends on axioms: [propext]
```

核验的是上述定理相对于本支定义的推导，不是对原文解释的认证。
