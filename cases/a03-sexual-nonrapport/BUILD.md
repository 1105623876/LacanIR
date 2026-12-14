# A03｜复现记录

核验范围：下列 Lean 文件及具名定理的公理依赖。原文、翻译和解释是否恰当不在机器核验范围内。仅用 Lean 隐式导入的 Init。

- `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- [SOURCE.md](SOURCE.md) 冻结时 SHA-256：`264d8322e2e951185fb2e991340878b43c12ee149cef06f8b7b67628b732d504`
- 从仓库根目录运行下列命令；冻结时两步均退出 0，无警告。

## [opening-and-encounter](interpretations/opening-and-encounter/Model.lean)

Model.lean SHA-256：`fa27ae7123739c37bec245f965265487d4069976667a65df5b093368cc8536b1`

```sh
lean -DwarningAsError=true -DautoImplicit=false cases/a03-sexual-nonrapport/interpretations/opening-and-encounter/Model.lean
{ cat cases/a03-sexual-nonrapport/interpretations/opening-and-encounter/Model.lean; printf '\n'; cat <<'AUDIT'
#print axioms A03.uniformIff
#print axioms A03.collision
#print axioms A03.ifNever
#print axioms A03.recoding
#print axioms A03.twoContinuations
#print axioms A03.notTheSameNegation
#print axioms A03.retrospective
AUDIT
} | lean -DwarningAsError=true -DautoImplicit=false --stdin
```

```text
'A03.uniformIff' does not depend on any axioms
'A03.collision' does not depend on any axioms
'A03.ifNever' does not depend on any axioms
'A03.recoding' does not depend on any axioms
'A03.twoContinuations' does not depend on any axioms
'A03.notTheSameNegation' does not depend on any axioms
'A03.retrospective' does not depend on any axioms
```
