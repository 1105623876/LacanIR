# A01｜复现记录

核验范围：下列 Lean 文件及具名定理的公理依赖。原文、翻译和解释是否恰当不在机器核验范围内。仅用 Lean 隐式导入的 Init。

- `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- [SOURCE.md](SOURCE.md) 冻结时 SHA-256：`5e99abdf0caa789f199c81f392b93729d93e08cb0d6eaf6e995eb33e1b09541b`
- 从仓库根目录运行下列命令；冻结时两步均退出 0，无警告。

## [seal-and-enumeration](interpretations/seal-and-enumeration/Model.lean)

Model.lean SHA-256：`504cd9d4589e3afcd73f65ffb4eb4d23c5e56fa7f9cf51ab025c4c650230cfa2`

```sh
lean -DwarningAsError=true -DautoImplicit=false cases/a01-boundary-exception/interpretations/seal-and-enumeration/Model.lean
{ cat cases/a01-boundary-exception/interpretations/seal-and-enumeration/Model.lean; printf '\n'; cat <<'AUDIT'
#print axioms A01.addCard
#print axioms A01.readBack
#print axioms A01.reconstruct
#print axioms A01.noSeal
#print axioms A01.closedOK
#print axioms A01.twoBooks
#print axioms A01.wrongEnd
#print axioms A01.noCardOnlyCriterion
AUDIT
} | lean -DwarningAsError=true -DautoImplicit=false --stdin
```

```text
'A01.addCard' does not depend on any axioms
'A01.readBack' does not depend on any axioms
'A01.reconstruct' does not depend on any axioms
'A01.noSeal' does not depend on any axioms
'A01.closedOK' does not depend on any axioms
'A01.twoBooks' does not depend on any axioms
'A01.wrongEnd' does not depend on any axioms
'A01.noCardOnlyCriterion' does not depend on any axioms
```
