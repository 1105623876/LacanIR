# Lean 核验记录

[证明文件](Model.lean) · [本支说明](README.md) · [对应原文](../../SOURCE.md)

`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`

从仓库根目录运行（文件末尾已含 `#print axioms`）：

```sh
lean -DwarningAsError=true -DautoImplicit=false cases/b05-object-cause/interpretations/substitute-first/Model.lean
sha256sum cases/b05-object-cause/interpretations/substitute-first/Model.lean cases/b05-object-cause/SOURCE.md
```

退出码：**0**。只用 Lean 自带的 Init。对应 SHA-256：

```text
f50359568fa57806034941943fb9bffe7febff3b6da4387f2ba34c6dd3d494dd  cases/b05-object-cause/interpretations/substitute-first/Model.lean
ea315050c916660b3877c329fa735314f68669b33c026703ec7dcd03e1ffdcbe  cases/b05-object-cause/SOURCE.md
```

公理依赖（Lean 原样输出）：

```text
'SupportB05.exactResponse' does not depend on any axioms
'SupportB05.targetInsufficient' does not depend on any axioms
'SupportB05.stoppingIdentifies' depends on axioms: [propext]
'SupportB05.persistingAmbiguous' does not depend on any axioms
'SupportB05.stableConditionNewTarget' does not depend on any axioms
'SupportB05.twoProbesRecover' does not depend on any axioms
```

核验的是上述定理相对于本支定义的推导，不是对原文解释的认证。
