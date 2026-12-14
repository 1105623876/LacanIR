# A07｜复现记录

核验范围：下列 Lean 文件及具名定理的公理依赖。原文、翻译和解释是否恰当不在机器核验范围内。仅用 Lean 隐式导入的 Init。

- `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- [SOURCE.md](SOURCE.md) 冻结时 SHA-256：`ca7a8bea653aa266f588bdd39d57b1539fb03e772325a7e9b5137622befcb1da`
- 从仓库根目录运行下列命令；冻结时两步均退出 0，无警告。

## [chain-and-roster](interpretations/chain-and-roster/Model.lean)

Model.lean SHA-256：`27870021dfba6b93ff2a78932842f774db1e75be1d5ddacc165aa2685f571157`

```sh
lean -DwarningAsError=true -DautoImplicit=false cases/a07-signifier-represents/interpretations/chain-and-roster/Model.lean
{ cat cases/a07-signifier-represents/interpretations/chain-and-roster/Model.lean; printf '\n'; cat <<'AUDIT'
#print axioms A07.noOriginalLost
#print axioms A07.losslessIff
#print axioms A07.decorative
#print axioms A07.extraRow
#print axioms A07.observedPairResolves
#print axioms A07.noFirstAndPersonRule
#print axioms A07.actualLookup
AUDIT
} | lean -DwarningAsError=true -DautoImplicit=false --stdin
```

```text
'A07.noOriginalLost' does not depend on any axioms
'A07.losslessIff' does not depend on any axioms
'A07.decorative' does not depend on any axioms
'A07.extraRow' does not depend on any axioms
'A07.observedPairResolves' does not depend on any axioms
'A07.noFirstAndPersonRule' does not depend on any axioms
'A07.actualLookup' does not depend on any axioms
```
