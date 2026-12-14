# Lean 核验记录

[证明文件](Model.lean) · [本支说明](README.md) · [对应原文](../../SOURCE.md)

`Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`

从仓库根目录运行（文件末尾已含 `#print axioms`）：

```sh
lean -DwarningAsError=true -DautoImplicit=false cases/b07-separation-lack/interpretations/directed-probe/Model.lean
sha256sum cases/b07-separation-lack/interpretations/directed-probe/Model.lean cases/b07-separation-lack/SOURCE.md
```

退出码：**0**。只用 Lean 自带的 Init。对应 SHA-256：

```text
8224748eeb79b20f0771edb8dc4af37609366836942eb70c69e24cdb2b44b01a  cases/b07-separation-lack/interpretations/directed-probe/Model.lean
0fd6663445821d22a8fcbfb9370a7a886ef00ae2dde0cb2fcb96e2a923edbbc1  cases/b07-separation-lack/SOURCE.md
```

公理依赖（Lean 原样输出）：

```text
'SeparationB07.toggle' depends on axioms: [propext]
'SeparationB07.readout' depends on axioms: [propext]
'SeparationB07.eraseDirection' depends on axioms: [propext]
'SeparationB07.controlledContrast' depends on axioms: [propext]
'SeparationB07.noUnlabelledRule' depends on axioms: [propext, Quot.sound]
```

核验的是上述定理相对于本支定义的推导，不是对原文解释的认证。
