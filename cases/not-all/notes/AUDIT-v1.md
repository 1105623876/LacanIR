> 首轮冻结记录。旧命令和路径仅供追溯；本版请从根目录运行 `python3 scripts/verify.py --case not-all`。

# 001｜复现与公理审计

在本目录运行（需要 Lean 4.36.0；仅用隐式导入的 Init，无 Mathlib 或 Lake 项目依赖）：

```sh
lean -DwarningAsError=true Pilot.lean
sh audit.sh
```

`audit.sh` 先显示版本并检查源文件，再将同一源文件和 13 条 `#print axioms` 一并交给 Lean。它输出依赖供人核对，不会自动判定新加入的公理是否合理。源码可单独交给盲读者。

2026-12-13 UTC 实测：Lean 4.36.0，x86_64-unknown-linux-gnu，commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`；两项命令均退出 0，无警告。冻结的 `Pilot.lean` SHA-256：`9caa7c88e4ee5825c237e14dd15079c5015643496b361a21b88c00b20160212a`。

| 定理 | Lean 报出的公理依赖 |
|---|---|
| `Literal.incompatible`、`Kripke.terminalFuture` | `propext`、`Classical.choice`、`Quot.sound`（使用 `Classical.byContradiction`） |
| `Literal.pointwise`、`Kripke.pointwise`、`Kripke.finiteList`、`Kripke.finiteDomain` | 无 |
| `Kripke.Chain` 下的 `eventually`、`noEx`、`pending`、`neverAll`、`notAllForced`、`pair`、`shiftFails` | 无 |

**修订记录**：第一版用 `max w x` 取后继、`List.mem_cons` 拆分成员关系，证明通过但引入了 `propext`。改用 `w+x` 和直接分析列表成员的构造子，相关依赖消失。补入 `pending` 明示“未断定”和“断定否定”的差异。没有以搜索超时或未找到模型作为不可能性的证据。

**工具链**：使用 [Lean 官方 Linux 发行包](https://github.com/leanprover/lean4/releases/download/v4.36.0/lean-4.36.0-linux.tar.zst)，校验 SHA-256 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`。最初裁剪安装时缺少 `Init.ir`，从同一校验过的包补齐 IR 后重新验证。只核验本文件，不涉及原文考据、远程 CI 或其他平台。
