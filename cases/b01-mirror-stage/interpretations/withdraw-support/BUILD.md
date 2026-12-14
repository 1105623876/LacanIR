# Lean 核验记录

[证明文件](Model.lean) · [本支说明](README.md) · [对应原文](../../SOURCE.md)

`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`

从仓库根目录运行（文件末尾已含 `#print axioms`）：

```sh
lean -DwarningAsError=true -DautoImplicit=false cases/b01-mirror-stage/interpretations/withdraw-support/Model.lean
sha256sum cases/b01-mirror-stage/interpretations/withdraw-support/Model.lean cases/b01-mirror-stage/SOURCE.md
```

退出码：**0**。只用 Lean 自带的 Init。对应 SHA-256：

```text
2eab92cdbd635a93a8fb75f282bb765112220e2478c9702fbbcf1c70c81fc22e  cases/b01-mirror-stage/interpretations/withdraw-support/Model.lean
7218614fae0e1c5bf12abe159ee8c41a32eddbdcaffe9628f4e5cac628ebdf95  cases/b01-mirror-stage/SOURCE.md
```

公理依赖（Lean 原样输出）：

```text
'MirrorB01.exactGap' depends on axioms: [propext]
'MirrorB01.noHiddenSupport' does not depend on any axioms
'MirrorB01.noOneFrameRule' does not depend on any axioms
'MirrorB01.indistinguishableCourses' does not depend on any axioms
```

核验的是上述定理相对于本支定义的推导，不是对原文解释的认证。
