> 首轮冻结记录。旧命令和路径仅供追溯；本版请从根目录运行 `python3 scripts/verify.py --case no-meta-guarantor`。

# 003 复现清单

在本目录使用 `lean-toolchain` 指定的 Lean 4.36.0，不需要 Mathlib 或其他实验文件：

```sh
sh audit.sh
```

- 确认首行版本为 4.36.0。脚本先以 `-DwarningAsError=true` 编译 `Pilot.lean`，再把八条 `#print axioms` 查询接到同一份源文件后从标准输入检查。
- 预期退出码为 0，八项均为 `does not depend on any axioms`。实测平台：Linux x86_64，Lean 4.36.0，提交 `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`；八项均符合。
- 核对 `NoMeta` 下的四个一般结论：`noExternal`、`coverageIff`、`uniformIff`、`viaBridge`。最后一项的桥接条件是参数，未作为公理引入。
- 核对 `NoMeta.Example` 下四项见证：`split` 与 `missing` 固定来源和场，只差一条保证；`insideOnly` 改为共同来源，`outsideOnly` 改为非封闭场。后二者是非等价对照，不能当作同一套前提下的两项推论。

“无公理依赖”指 Lean 定理的证明项。对法文的理解及试译假设不由类型检查器验证。
