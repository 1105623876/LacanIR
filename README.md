# LacanIR

**简体中文** · [English](README.en.md)　　[案例索引](cases/README.md) · [跨案例实验](experiments/README.md) · [首辑研究札记](docs/first-series.zh.md) · [复现](docs/verification/README.md)

> We do not aim to prove Jacques Lacan right. We aim to make Lacan formally disputable in Lean 4.

## 走完一圈，还能再走一步吗？

拉康在米兰画了一张资本主义话语图。沿着箭头，从被划杠的主体出发，四步后又回到出发点。

```text
$  →  S₁  →  S₂  →  a  →  $
```

把这张图交给两个人。两人起手都有四枚筹码。甲每走一步，手里的筹码照旧。乙每走一步，交出一枚筹码。

| | 出发时 | 四步后 | 第五步 |
|---|---|---|---|
| 甲 | `$`，4 枚 | `$`，4 枚 | 能走 |
| 乙 | `$`，4 枚 | `$`，0 枚 | 走不了 |

擦掉筹码数，两人画出的箭头完全一样。还有一件更奇怪的事。**无论你想看多长的有限行程，乙都可以靠增加初始筹码走给你看。可你给他任何一笔有限的筹码，他终究会停。**

筹码是我们加的。拉康在讲演中谈到运转过快和耗尽。Lean 能证明，上面这张图单独决定不了循环能否持续。至于筹码有没有资格进入对拉康的解释，争论从这里开始。

[回到米兰讲演和原图](cases/capitalist-discourse/COMPARE.md) · [比较两套规则](cases/capitalist-discourse/README.md) · [检查耗尽证明](cases/capitalist-discourse/interpretations/depleting-loop/Results.lean.inc) · [读两支对照证明](cases/capitalist-discourse/comparison/Separation.lean.inc)

## 怎样知道形式化的还是拉康？

LacanIR 想从拉康的基本构想出发，追问它们还会推出什么，包括拉康本人也可能没有预料到的后果。每个案例都得经得起两个方向的追问。

从文本走向证明，**原文凭什么允许这个定义？** 从证明回到文本，**如果把数学符号译回去，我们回答的还是原来那个问题吗？**

同一段话可以有互相冲突的读法。我们把原文出处、添加的假设、Lean 证明和对这次翻译的异议放在一起。一个反例可以迫使我们放弃某种读法。也可能是反例本身暴露了我们换了问题。

| 从这个问题读起 | 看哪一步值得争论 |
|---|---|
| [无一例外，怎么还会「非全」？](cases/not-all/README.md) | 换一种否定的语义，两式可以共真。再问一句，[例外怎样使全体成立](cases/a02-masculine-exception/README.md)？ |
| [为什么恰好有四种话语？](cases/a04-four-discourses/README.md) | 固定四个位置及相继次序才得到四种排法。只检验四步复位，原地不动也能通过。 |
| [读到「他在研究所」，「在」是什么意思？](cases/b02-retroactive-punctuation/RERUN.md) | 接「工作」或「有案例」再回头读。后来才能确定，是否意味着先前一定判断错了？ |
| [剪去一环，另外两环自由了吗？](cases/c06-borromean/RERUN-REVIEW.md) | 模型要求存在一种拆尽次序。这个条件能表达拉康所说的「自由」吗？ |

[按主题浏览全部案例 →](cases/README.md)　首批材料包括 3 个预实验和 21 个后续案例，其中 8 案保留了第二次尝试与独立复核。

## 在本地检验

需要 Python 3.9+ 和 [lean-toolchain](lean-toolchain) 指定的 Lean 4，无需 Mathlib。在仓库根目录运行以下命令。

```sh
python3 scripts/verify.py
python3 scripts/verify.py --case capitalist-discourse
```

第一条检查全部案例，第二条只检查本文开头的例子。[GitHub Actions](.github/workflows/ci.yml) 使用同一入口。[复现说明](docs/verification/README.md) 记录了如何选择编译器、还原预实验源码，以及如何区分历史核验记录和当前检查。
