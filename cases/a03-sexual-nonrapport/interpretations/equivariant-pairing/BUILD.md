# A03｜复跑分支核验

核验范围：下列 Lean 文件及具名定理的公理依赖。原文、翻译和解释是否恰当不在机器核验范围内。仅用 Lean 隐式导入的 Init。

- `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- [SOURCE.md](../../SOURCE.md) 冻结时 SHA-256：`264d8322e2e951185fb2e991340878b43c12ee149cef06f8b7b67628b732d504`
- 从仓库根目录运行下列命令；冻结时两步均退出 0，无警告。

## [equivariant-pairing](Model.lean)

Model.lean SHA-256：`56397daa564c3801a98423a179dda4ca994999ee9e9b6e7a4ac5b136de3c706e`

```sh
lean -DwarningAsError=true -DautoImplicit=false cases/a03-sexual-nonrapport/interpretations/equivariant-pairing/Model.lean
{ cat cases/a03-sexual-nonrapport/interpretations/equivariant-pairing/Model.lean; printf '\n'; cat <<'AUDIT'
#print axioms A03Pair.inverseGivesBij
#print axioms A03Pair.bijId
#print axioms A03Pair.fixedPointObstruction
#print axioms A03Pair.markRule
#print axioms A03Pair.bothBijections
#print axioms A03Pair.swapRBijection
#print axioms A03Pair.rightAlone
#print axioms A03Pair.noInvariantBlank
#print axioms A03Pair.existsButNotInvariant
#print axioms A03Pair.rightInkDistinct
#print axioms A03Pair.crossMatches
#print axioms A03Pair.coloredSolution
#print axioms A03Pair.symmetryChanged
#print axioms A03Pair.otherUnique
#print axioms A03Pair.straightAlsoInvariant
#print axioms A03Pair.onlyMatchingRule
AUDIT
} | lean -DwarningAsError=true -DautoImplicit=false --stdin
```

```text
'A03Pair.inverseGivesBij' does not depend on any axioms
'A03Pair.bijId' does not depend on any axioms
'A03Pair.fixedPointObstruction' does not depend on any axioms
'A03Pair.markRule' does not depend on any axioms
'A03Pair.bothBijections' does not depend on any axioms
'A03Pair.swapRBijection' does not depend on any axioms
'A03Pair.rightAlone' does not depend on any axioms
'A03Pair.noInvariantBlank' does not depend on any axioms
'A03Pair.existsButNotInvariant' does not depend on any axioms
'A03Pair.rightInkDistinct' does not depend on any axioms
'A03Pair.crossMatches' does not depend on any axioms
'A03Pair.coloredSolution' does not depend on any axioms
'A03Pair.symmetryChanged' does not depend on any axioms
'A03Pair.otherUnique' does not depend on any axioms
'A03Pair.straightAlsoInvariant' does not depend on any axioms
'A03Pair.onlyMatchingRule' does not depend on any axioms
```
