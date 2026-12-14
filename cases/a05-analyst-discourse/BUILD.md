# A05｜复现记录

核验范围：下列 Lean 文件及具名定理的公理依赖。原文、翻译和解释是否恰当不在机器核验范围内。仅用 Lean 隐式导入的 Init。

- `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- [SOURCE.md](SOURCE.md) 冻结时 SHA-256：`ad7029b2fdcf49619bd82cb091dde67e0bf39a9ad5a98179e13721b3aaf96ee7`
- 从仓库根目录运行下列命令；冻结时两步均退出 0，无警告。

## [speaker-and-layout](interpretations/speaker-and-layout/Model.lean)

Model.lean SHA-256：`00616199253293d4c20432fefafcbaa8a0af9f1672f617f54e32a95e7f5873ab`

```sh
lean -DwarningAsError=true -DautoImplicit=false cases/a05-analyst-discourse/interpretations/speaker-and-layout/Model.lean
{ cat cases/a05-analyst-discourse/interpretations/speaker-and-layout/Model.lean; printf '\n'; cat <<'AUDIT'
#print axioms A05.reconstruction
#print axioms A05.everyLead
#print axioms A05.cornerSuffices
#print axioms A05.sameSpeaker
#print axioms A05.changeProfile
#print axioms A05.noProfileRule
#print axioms A05.topRowInsufficient
AUDIT
} | lean -DwarningAsError=true -DautoImplicit=false --stdin
```

```text
'A05.reconstruction' does not depend on any axioms
'A05.everyLead' does not depend on any axioms
'A05.cornerSuffices' does not depend on any axioms
'A05.sameSpeaker' does not depend on any axioms
'A05.changeProfile' does not depend on any axioms
'A05.noProfileRule' does not depend on any axioms
'A05.topRowInsufficient' does not depend on any axioms
```
