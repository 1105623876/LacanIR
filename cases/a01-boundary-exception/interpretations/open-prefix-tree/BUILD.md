# A01｜复跑分支核验

核验范围：下列 Lean 文件及具名定理的公理依赖。原文、翻译和解释是否恰当不在机器核验范围内。仅用 Lean 隐式导入的 Init。

- `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- [SOURCE.md](../../SOURCE.md) 冻结时 SHA-256：`5e99abdf0caa789f199c81f392b93729d93e08cb0d6eaf6e995eb33e1b09541b`
- 从仓库根目录运行下列命令；冻结时两步均退出 0，无警告。

## [open-prefix-tree](Model.lean)

Model.lean SHA-256：`161ca53ee846a1a966128b550aab4e9591a8265966089cb73db655f03fcf72ad`

```sh
lean -DwarningAsError=true -DautoImplicit=false cases/a01-boundary-exception/interpretations/open-prefix-tree/Model.lean
{ cat cases/a01-boundary-exception/interpretations/open-prefix-tree/Model.lean; printf '\n'; cat <<'AUDIT'
#print axioms A01Tree.classifierIff
#print axioms A01Tree.appendScan
#print axioms A01Tree.afterScan
#print axioms A01Tree.appendMarked
#print axioms A01Tree.fillPlaces
#print axioms A01Tree.finish
#print axioms A01Tree.twoCompletions
#print axioms A01Tree.disagreement
#print axioms A01Tree.nothingAfterZero
#print axioms A01Tree.fixedIffNoPlace
#print axioms A01Tree.tipsLength
#print axioms A01Tree.tipsFixEnd
#print axioms A01Tree.noPrefixClassifier
#print axioms A01Tree.classifierWithTips
#print axioms A01Tree.oneTreeVsForest
AUDIT
} | lean -DwarningAsError=true -DautoImplicit=false --stdin
```

```text
'A01Tree.classifierIff' does not depend on any axioms
'A01Tree.appendScan' does not depend on any axioms
'A01Tree.afterScan' does not depend on any axioms
'A01Tree.appendMarked' does not depend on any axioms
'A01Tree.fillPlaces' does not depend on any axioms
'A01Tree.finish' does not depend on any axioms
'A01Tree.twoCompletions' does not depend on any axioms
'A01Tree.disagreement' does not depend on any axioms
'A01Tree.nothingAfterZero' does not depend on any axioms
'A01Tree.fixedIffNoPlace' does not depend on any axioms
'A01Tree.tipsLength' does not depend on any axioms
'A01Tree.tipsFixEnd' does not depend on any axioms
'A01Tree.noPrefixClassifier' does not depend on any axioms
'A01Tree.classifierWithTips' does not depend on any axioms
'A01Tree.oneTreeVsForest' does not depend on any axioms
```
