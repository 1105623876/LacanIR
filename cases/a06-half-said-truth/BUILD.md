# A06｜复现记录

核验范围：下列 Lean 文件及具名定理的公理依赖。原文、翻译和解释是否恰当不在机器核验范围内。仅用 Lean 隐式导入的 Init。

- `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- [SOURCE.md](SOURCE.md) 冻结时 SHA-256：`fe7d44ebdc3c60afb261aebc96b50bb41b76b15d2f035bfc5fa5a66dac333c0a`
- 从仓库根目录运行下列命令；冻结时两步均退出 0，无警告。

## [reserved-direction](interpretations/reserved-direction/Model.lean)

Model.lean SHA-256：`5f86f843644b6832430cfe750ba09e62cc7e897c47eefd1986573cf612416134`

```sh
lean -DwarningAsError=true -DautoImplicit=false cases/a06-half-said-truth/interpretations/reserved-direction/Model.lean
{ cat cases/a06-half-said-truth/interpretations/reserved-direction/Model.lean; printf '\n'; cat <<'AUDIT'
#print axioms A06.differentPapers
#print axioms A06.riddle
#print axioms A06.citation
#print axioms A06.fullCopy
#print axioms A06.sameCountOppositeTask
#print axioms A06.noSplice
AUDIT
} | lean -DwarningAsError=true -DautoImplicit=false --stdin
```

```text
'A06.differentPapers' does not depend on any axioms
'A06.riddle' does not depend on any axioms
'A06.citation' does not depend on any axioms
'A06.fullCopy' does not depend on any axioms
'A06.sameCountOppositeTask' does not depend on any axioms
'A06.noSplice' does not depend on any axioms
```
