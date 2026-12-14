# A04｜复现记录

核验范围：下列 Lean 文件及具名定理的公理依赖。原文、翻译和解释是否恰当不在机器核验范围内。仅用 Lean 隐式导入的 Init。

- `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- [SOURCE.md](SOURCE.md) 冻结时 SHA-256：`2556d8e85b899c68658a4e30e6f419802a04842d8e6dee71071b0531cd8e2f9b`
- 从仓库根目录运行下列命令；冻结时两步均退出 0，无警告。

## [fixed-grid](interpretations/fixed-grid/Model.lean)

Model.lean SHA-256：`012f4347b5dd0db2761ed5683173af3b4678ce014395bef229a7de0b9313c45c`

```sh
lean -DwarningAsError=true -DautoImplicit=false cases/a04-four-discourses/interpretations/fixed-grid/Model.lean
{ cat cases/a04-four-discourses/interpretations/fixed-grid/Model.lean; printf '\n'; cat <<'AUDIT'
#print axioms A04.classify
#print axioms A04.sameInventory
#print axioms A04.movingFrame
#print axioms A04.returnsBothWays
#print axioms A04.recordedSequence
#print axioms A04.fourDifferent
#print axioms A04.fourDifferentGrids
#print axioms A04.falsePositives
#print axioms A04.unorderedSwap
AUDIT
} | lean -DwarningAsError=true -DautoImplicit=false --stdin
```

```text
'A04.classify' does not depend on any axioms
'A04.sameInventory' does not depend on any axioms
'A04.movingFrame' does not depend on any axioms
'A04.returnsBothWays' does not depend on any axioms
'A04.recordedSequence' does not depend on any axioms
'A04.fourDifferent' does not depend on any axioms
'A04.fourDifferentGrids' does not depend on any axioms
'A04.falsePositives' does not depend on any axioms
'A04.unorderedSwap' does not depend on any axioms
```
