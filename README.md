# LacanIR

**简体中文** · [English](README.en.md)　 /　 [判决地图](docs/verdicts.zh.md) · [研究关系图](docs/connections.zh.md) · [基础案例](cases/README.md) · [跨案例实验](experiments/README.md) · [复现](docs/verification/README.md) · [MITNC-1.0](LICENSE)

> We do not aim to prove Jacques Lacan right. We aim to make Lacan formally disputable in Lean 4.

**如果每一次言说都说不完，是否有某一件事永远说不出来？**

有人说「我同意」。他真的同意，还是在说反话，或只是举例？加一页说明，把刚才的用法写清楚。可这页说明本身也可以是认真的，或是另一个例子。

| 读到哪里 | 第一句的用法 | 第一页说明的用法 | 第二页说明的用法 |
|---|:---:|:---:|:---:|
| 第一句 | 未定 | — | — |
| 第一页说明 | 已知 | 未定 | — |
| 第二页说明 | 已知 | 已知 | 未定 |

照这样一直写下去。每行都漏一项，沿任意一列往下读，那一项却总能补上。

<details>
<summary><b>如果一次读完所有有限页呢？</b></summary>

把读完全部记录当作一种观察，旧用途就全部确定。若再说一句「我读完了」，那一次报告又成了一个有待说明的事件。这里发生变化的是我们把哪些发生算进了问题。

[原文与两次尝试](cases/a06-half-said-truth/README.md) · [有限页的证明](experiments/cross-case/HalfSaying.lean#L69) · [把读完也算进去](experiments/enunciation/Omega.lean#L90)

</details>

### 两份报告，什么时候不再能互换？

你和我分别提交了两份呈现同一档案的报告。今天有人说，「我指的是你昨天交的那一份。」现在还可以把两份报告互换吗？

<details>
<summary><b>试着固定那句回应</b></summary>

固定旧档案，让后来的引用一起更名，两次报告可以互换。要求那句指向你的回应原封不动地留在原位，交换就失败了。后来出现的一句话，足以区分过去两个可互换的位置。

[读思想实验](docs/places.zh.md) · [允许互换](experiments/places/Replacement.lean#L154) · [固定回应](experiments/places/Replacement.lean#L32)

</details>

### 那本更好的小说，最好永远别写出来吗？

看完一部失败的电影，你迫不及待去读原著。结果又失望了一次。你在电影院里想象的那本好书，原作者也没写出来。

<details>
<summary><b>把它写出来，再请人读一次</b></summary>

小说把三场戏写成 `001`，电影拍成 `011`。若改写仍然只用两类处理方式，又要补上两部作品各自遗漏的区别，就只能写成 `010`，允许对调 0 和 1。现在把电影和新书交给另一位读者。照同一条规则，他期待的那本书恰好成了原著。

这能推翻「第三项总是更好」。但换成四场戏，我们也找到了出版后仍可一致地排在两部旧作之上的候选。

[齐泽克的例子与我们的改写](docs/virtual.zh.md) · [三场戏](experiments/virtual/Adaptation.lean#L59) · [让猜想失败的第四场](experiments/virtual/Publication.lean#L145)

</details>

## 哪些推论经得住检验？

我们从一段原文中提出几种可争论的读法，把各自的条件写进 Lean 4。**判决只针对写明的推论。** 读完证明，还要回到原文追问，凭什么这样翻译？

| 命题 | 判决 | 关键一步 |
|---|---|---|
| [四话语恰有四种排法](cases/a04-four-discourses/README.md) | ✓ 有条件成立 | 固定格位和相继次序。[只查四步复位会误判](cases/a04-four-discourses/interpretations/fixed-grid/Model.lean#L77)。 |
| [图上有环，运行就不会停](cases/capitalist-discourse/COMPARE.md) | ✗ 有反例 | 每步花一枚筹码。四步回到原位，[第五步却走不了](cases/capitalist-discourse/interpretations/depleting-loop/Results.lean.inc#L26)。 |
| [两行例子能证明两个能指都不可少](cases/a07-signifier-represents/SOURCE.md) | ≈ 证据不足 | 「七号，报到」「七号，缺席」中，[只读第二项就足够](experiments/cross-case/BlindSpots.lean#L14)。 |
| [永远能继续，所有旧机会便都还在](docs/dire-dit.zh.md) | ✗ 有反例 | [不再汇合的分支](experiments/dire-dit/Reentry.lean#L68)可以无限延伸。 |
| [三囚犯必须抢先断言才能确定自己的颜色](cases/d01-logical-time/README.md) | ? 尚待解释 | [谁先看见谁犹豫](cases/d01-logical-time/interpretations/suspensions/Model.lean#L90)能决定证据是否足够。时间的紧迫性仍待解释。 |

**[打开判决地图，查看全部 25 案与跨案例实验 →](docs/verdicts.zh.md)**

## 同一个问题怎样走进另一个模型？

```mermaid
flowchart TD
  A["每次说明都有自己的用法"] --> B["每页有遗漏"]
  B --x C["有一项永久遗漏"]
  A --> D["把读完档案也记作一次发生"]
  D --> E["一条回应能区分两次报告"]
  E -.-> F["行动能为自己的判断创造证据吗？"]
```

实线有构造或证明，叉号处有反例，虚线留下待论证的联系。[沿四条研究路线逐步查证 →](docs/connections.zh.md)

## 我们在哪里改了主意？

- **数对了，仍然认错了。** 两种筛法共同选出五张图。换个旋转起点，仍然有五张，[第五张却变了](experiments/cross-case/Discourse.lean#L55)。
- **三者互锁，用两两等待就够了。** 甲等乙、乙等丙、丙等甲。改问任意删去一件后是否谁都能先走，[原来的两个解又全部消失](experiments/cross-case/Freedom.lean#L21)。
- **两次停顿就证明了逻辑时间吗？** 让所有人公开、同步地停下，[两种模型排除的颜色分配完全一样](cases/d01-logical-time/interpretations/suspensions/Model.lean#L208)。只看最终答案，分不出它们。

[首辑研究札记](docs/first-series.zh.md) · [原文与案例索引](cases/README.md) · [实验和证明索引](experiments/README.md)

## 本地复现

使用 Python 3.9+ 和 [仓库指定的 Lean 4](lean-toolchain)，无需 Mathlib。在仓库根目录运行以下两条命令。

```sh
python3 scripts/verify.py
python3 experiments/check.py
```

[Lean CI](.github/workflows/ci.yml) 先检查基础案例，再编译全部跨案例实验。[复现说明与历史记录](docs/verification/README.md)
