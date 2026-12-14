# Lean 核验记录

[证明文件](Model.lean) · [本支说明](README.md) · [对应原文](../../SOURCE.md)

`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`

从仓库根目录运行（文件末尾已含 `#print axioms`）：

```sh
lean -DwarningAsError=true -DautoImplicit=false cases/b06-alienation-forced-choice/interpretations/dependency-pruning/Model.lean
sha256sum cases/b06-alienation-forced-choice/interpretations/dependency-pruning/Model.lean cases/b06-alienation-forced-choice/SOURCE.md
```

退出码：**0**。只用 Lean 自带的 Init。对应 SHA-256：

```text
887b86c7f6704ef9fc6c87992effbefe31b2485159395c14fb27e0dcfbae9b17  cases/b06-alienation-forced-choice/interpretations/dependency-pruning/Model.lean
48a349687a3dc6c46986c020a1dc5b466b71510e207eecf8e5e0cf4d798098ab  cases/b06-alienation-forced-choice/SOURCE.md
```

公理依赖（Lean 原样输出）：

```text
'ChoiceB06.keepSupported' does not depend on any axioms
'ChoiceB06.greatest' does not depend on any axioms
'ChoiceB06.onePassCanFail' does not depend on any axioms
'ChoiceB06.lossesByEdge' depends on axioms: [propext]
'ChoiceB06.detachedKeepsBothOptionsIntact' depends on axioms: [propext]
```

核验的是上述定理相对于本支定义的推导，不是对原文解释的认证。
