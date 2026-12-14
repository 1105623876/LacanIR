# Lean 核验记录

[证明文件](Model.lean) · [本支说明](README.md) · [对应原文](../../SOURCE.md)

`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`

从仓库根目录运行（文件末尾已含 `#print axioms`）：

```sh
lean -DwarningAsError=true -DautoImplicit=false cases/b02-retroactive-punctuation/interpretations/parse-forest/Model.lean
sha256sum cases/b02-retroactive-punctuation/interpretations/parse-forest/Model.lean cases/b02-retroactive-punctuation/SOURCE.md
```

退出码：**0**。只用 Lean 自带的 Init。对应 SHA-256：

```text
6e5b7f9b4d4b5119938fd44c96338c89f810794f7e28c10530610ba617d86da7  cases/b02-retroactive-punctuation/interpretations/parse-forest/Model.lean
96eb361d9f489fd0913007c9ba3db8ea18d40a56376b5c16796fddbb496d4361  cases/b02-retroactive-punctuation/SOURCE.md
```

公理依赖（Lean 原样输出）：

```text
'PunctuationB02.filterOnly' depends on axioms: [propext, Classical.choice, Quot.sound]
'PunctuationB02.bothOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
'PunctuationB02.noEarlyCommitment' depends on axioms: [propext, Classical.choice, Quot.sound]
'PunctuationB02.lateRule' depends on axioms: [propext, Classical.choice, Quot.sound]
'PunctuationB02.lateUnique' depends on axioms: [propext, Classical.choice, Quot.sound]
'PunctuationB02.dropLexicon' depends on axioms: [propext, Classical.choice, Quot.sound]
```

核验的是上述定理相对于本支定义的推导，不是对原文解释的认证。
