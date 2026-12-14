# A06｜复跑分支核验

核验范围：下列 Lean 文件及具名定理的公理依赖。原文、翻译和解释是否恰当不在机器核验范围内。仅用 Lean 隐式导入的 Init。

- `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- [SOURCE.md](../../SOURCE.md) 冻结时 SHA-256：`fe7d44ebdc3c60afb261aebc96b50bb41b76b15d2f035bfc5fa5a66dac333c0a`
- 从仓库根目录运行下列命令；冻结时两步均退出 0，无警告。

## [nested-use](Model.lean)

Model.lean SHA-256：`23b96f9105691abe838c2e59104a29bd7ae101a95832f27a2a242f039d17ddc2`

```sh
lean -DwarningAsError=true -DautoImplicit=false cases/a06-half-said-truth/interpretations/nested-use/Model.lean
{ cat cases/a06-half-said-truth/interpretations/nested-use/Model.lean; printf '\n'; cat <<'AUDIT'
#print axioms A06Supplement.recoverEpisode
#print axioms A06Supplement.recoverBothFields
#print axioms A06Supplement.booleanCollision
#print axioms A06Supplement.oneBitNotEnough
#print axioms A06Supplement.restoreExact
#print axioms A06Supplement.reportExact
#print axioms A06Supplement.tracks
#print axioms A06Supplement.firstUseAfterOne
#print axioms A06Supplement.allIffCurrent
#print axioms A06Supplement.twoUsesOfReport
#print axioms A06Supplement.ambiguity
#print axioms A06Supplement.noFiniteClosure
#print axioms A06Supplement.oneModeCloses
AUDIT
} | lean -DwarningAsError=true -DautoImplicit=false --stdin
```

```text
'A06Supplement.recoverEpisode' does not depend on any axioms
'A06Supplement.recoverBothFields' does not depend on any axioms
'A06Supplement.booleanCollision' does not depend on any axioms
'A06Supplement.oneBitNotEnough' does not depend on any axioms
'A06Supplement.restoreExact' does not depend on any axioms
'A06Supplement.reportExact' does not depend on any axioms
'A06Supplement.tracks' does not depend on any axioms
'A06Supplement.firstUseAfterOne' does not depend on any axioms
'A06Supplement.allIffCurrent' does not depend on any axioms
'A06Supplement.twoUsesOfReport' does not depend on any axioms
'A06Supplement.ambiguity' does not depend on any axioms
'A06Supplement.noFiniteClosure' does not depend on any axioms
'A06Supplement.oneModeCloses' does not depend on any axioms
```
