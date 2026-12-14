# A02｜复现记录

核验范围：下列 Lean 文件及具名定理的公理依赖。原文、翻译和解释是否恰当不在机器核验范围内。仅用 Lean 隐式导入的 Init。

- `Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)`
- [SOURCE.md](SOURCE.md) 冻结时 SHA-256：`8eeb3814270ede88386c63ec7e2c98c38acf2a43f1be2c3fc33826d98878bbf4`
- 从仓库根目录运行下列命令；冻结时两步均退出 0，无警告。

## [domain-and-default](interpretations/domain-and-default/Model.lean)

Model.lean SHA-256：`bd7a531da7150f63c441b2f88143d34763eb7bc0c96da44303b77fd807026649`

```sh
lean -DwarningAsError=true -DautoImplicit=false cases/a02-masculine-exception/interpretations/domain-and-default/Model.lean
{ cat cases/a02-masculine-exception/interpretations/domain-and-default/Model.lean; printf '\n'; cat <<'AUDIT'
#print axioms A02.sameDomain
#print axioms A02.fillCriterion
#print axioms A02.noNegative
#print axioms A02.falseDefaultFails
#print axioms A02.valid
#print axioms A02.restrictedPair
#print axioms A02.defaultMatters
#print axioms A02.erasedDifference
AUDIT
} | lean -DwarningAsError=true -DautoImplicit=false --stdin
```

```text
'A02.sameDomain' does not depend on any axioms
'A02.fillCriterion' does not depend on any axioms
'A02.noNegative' does not depend on any axioms
'A02.falseDefaultFails' does not depend on any axioms
'A02.valid' does not depend on any axioms
'A02.restrictedPair' does not depend on any axioms
'A02.defaultMatters' does not depend on any axioms
'A02.erasedDifference' does not depend on any axioms
```
