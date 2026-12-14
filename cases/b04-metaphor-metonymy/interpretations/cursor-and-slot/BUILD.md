# Lean 核验记录

[证明文件](Model.lean) · [本支说明](README.md) · [对应原文](../../SOURCE.md)

`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`

从仓库根目录运行（文件末尾已含 `#print axioms`）：

```sh
lean -DwarningAsError=true -DautoImplicit=false cases/b04-metaphor-metonymy/interpretations/cursor-and-slot/Model.lean
sha256sum cases/b04-metaphor-metonymy/interpretations/cursor-and-slot/Model.lean cases/b04-metaphor-metonymy/SOURCE.md
```

退出码：**0**。只用 Lean 自带的 Init。对应 SHA-256：

```text
a7947daa62577fae71e5e9ce9cd642e1fd05d8efd062e944e5e10691c7fc8b59  cases/b04-metaphor-metonymy/interpretations/cursor-and-slot/Model.lean
387caadd6cfbeec2ae741263181d45b744c60ac58c01b0a727715ec093337517  cases/b04-metaphor-metonymy/SOURCE.md
```

公理依赖（Lean 原样输出）：

```text
'EditingB04.sameFocus' does not depend on any axioms
'EditingB04.readingLeavesText' depends on axioms: [propext]
'EditingB04.writtenSubjects' does not depend on any axioms
'EditingB04.exactChange' depends on axioms: [propext, Quot.sound]
'EditingB04.recoverInThisGraph' depends on axioms: [propext]
'EditingB04.roundTrip' depends on axioms: [propext, Quot.sound]
```

核验的是上述定理相对于本支定义的推导，不是对原文解释的认证。
