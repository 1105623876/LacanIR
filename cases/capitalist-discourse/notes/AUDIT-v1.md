> 首轮冻结记录。旧命令和路径仅供追溯；本版请从根目录运行 `python3 scripts/verify.py --case capitalist-discourse`。

# 002｜复现与公理审计

在本目录运行（Lean 4.36.0，仅依赖隐式导入的 Init）：

```sh
lean -DwarningAsError=true Circulation.lean
sh audit.sh
```

2026-12-13 UTC 实测：Lean 4.36.0，x86_64-unknown-linux-gnu，commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`。两项命令均退出 0，无警告；`audit.sh` 逐条输出 `#print axioms` 供核对。14 条定理均为无公理依赖：

- 图与投影：`fourCycle`、`freeDiagram`、`spendDiagram`、`sameVisibleSteps`。
- 无条件运行：`freeInfinite`、`freeNeverStuck`。
- 存量约束：`spendStuckIff`、`spendWalk`、`spendStops`、`oneLap`、`balance`、`maximalLength`、`spendNoInfinite`。
- 反例：`diagramInsufficient`。

冻结文件 `Circulation.lean` SHA-256：`42d7987086d1e9ac2e60872e6dcf0a9f204efc9528adca28ccae738dde433ed2`。所读[演讲 PDF](https://ecole-lacanienne.net/wp-content/uploads/2016/04/1972-05-12.pdf) SHA-256：`1e055d7439e1601bcb7adab3498a5d6c816f0b82c34586de0d3417e5f0ef1a25`。检查第 5 页嵌图及第 10 页文字，不收录原始文件。

**修订记录**：初稿有 Lean 保留字和合取证明的语法错误，修正后通过。进一步补证相同正存量下的可见选择、停步充要条件及极大有限运行长度。改用自然数构造子互斥性直接排除后继等于零，消除了辅助引理引入的 `propext`。未把附加的存量约束当作图中已有的语义。没有测试远程 CI。
