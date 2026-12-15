# 研究关系图 · 一条推论能走多远？

[首页](../README.md) · [English](connections.en.md) · [判决地图](verdicts.zh.md) · [实验索引](../experiments/README.md)

**沿实线读证明，遇到叉号找反例，沿虚线提出异议。** 实线表示有明确的数学构造或推论，条件写在图下。末端带叉表示这一推法被挡住。虚线跨过了仍需解释的一步。实线也可以连接两种模型，它不把哲学概念画上等号。

## 1　每次说不完，究竟缺了什么？

```mermaid
flowchart TD
  H["半说 · 每页留下一个问题"] --> K["阶段模型中的非全"]
  H --x U["永远说不出的同一件事"]
  H --> L["读完所有有限页"]
  L --> S["把读完这件事记作报告"]
  S -.-> G["这份报告能为真理作保吗？"]
```

**把半说接到非全。** 在 [A06](../cases/a06-half-said-truth/RERUN.md) 的递归读法里，补充说明能还原旧话怎样被使用，本次说明却也有自己的用法。让用途序列无限延伸，就得到 [`HalfSaying · exactlyWhen`](../experiments/cross-case/HalfSaying.lean#L69) 的精确界限。把「在本页可以还原」代入 [001](../cases/not-all/README.md) 的阶段语义，[`HalfSaying · pair`](../experiments/cross-case/HalfSaying.lean#L79) 同时给出无例外和非全。每项都有下一页可查，这也挡住了通往永久遗漏的那根箭头。把记录能否还原读成阳具函数，仍欠文本理由。

**只改一个条件。** 允许在 ω 一次看到全部有限页，[`HalfSaying · limitChangesPair`](../experiments/cross-case/HalfSaying.lean#L137) 就改变了结论。若取得档案本身也算一次发生，[`Omega · atLimit`](../experiments/enunciation/Omega.lean#L90) 又把「读完材料」和「报告已成为自己的材料」分开。报告可以唯一指称自己，仍不能成为自己的严格前史，见 [`Acts · selfDescription`](../experiments/enunciation/Acts.lean#L98)。准许继续回应后，[`Omega · afterLimit`](../experiments/enunciation/Omega.lean#L97) 再次改变例外的判定。

**三个容易混淆的全称。** 在固定事件域上，处处无例外且非全，经典地等价于总能继续且任意两个事件能有共同未来（[`Provenance · pairIff`](../experiments/enunciation/Provenance.lean#L89)）。若把「已经在场」和「被用作材料」分开，结论见 [`Whole · globalLink`](../experiments/enunciation/Whole.lean#L65)。若量词只看当时可用的事件，连何时能发现例外都会改变（[`Actual · premature`](../experiments/enunciation/Actual.lean#L63)）。

**可数清单和真理。** 给每条严格增长的可数链一个上界，再允许每次继续，就能逃出任何可数清单及其前史（[`Diagonal · diagonal`](../experiments/enunciation/Diagonal.lean#L35)）。拿掉一个条件，[`Diagonal · finiteStages`](../experiments/enunciation/Diagonal.lean#L65) 与 [`Diagonal · singleLimit`](../experiments/enunciation/Diagonal.lean#L72) 分别给出可数模型。至于 [003](../cases/no-meta-guarantor/COMPARE.md) 的担保问题，[`Authority · independence`](../experiments/enunciation/Authority.lean#L94) 分开了有没有场外位置和有没有统一担保者。即便一份报告覆盖全部旧记录，也还缺一条从记录到担保的规则。

[沿原文回查《科学与真理》和《L’Étourdit》](enunciation.zh.md)

## 2　把名字擦掉，位置还在吗？

```mermaid
flowchart TD
  F["四话语的格位"] --> R["用箭头辨认位置"]
  R --x T["把箭头全读成严格的先后"]
  R -.-> P["同一位置能换人吗？"]
  A["固定既往档案"] --> P
  P --> Q["固定一条后来的回应"]
```

**从格子到箭头。** [A04](../cases/a04-four-discourses/SOURCE.md) 保留字母的相继次序。[A05](../cases/a05-analyst-discourse/SOURCE.md) 区分开口的人和图中的主导位置。再加入 1972 年的五箭头，把四点重新命名，主人话语与大学话语之间只剩一种匹配（[`Places · masterUniversity`](../experiments/places/Places.lean#L165)）。完整六箭头已经足以区分四点。要从中选出该断的边，仅要求出现没有入箭的点还有两解，再要求每点都有出箭才唯一（[`Tetrahedron · whichBreak`](../experiments/places/Tetrahedron.lean#L58)）。

**被挡住的推法。** 把五根箭头都读成严格的生成先后，三步就会推出某事先于自己（[`Replacement · noStrictReading`](../experiments/places/Replacement.lean#L244)）。另一个陷阱是认为两个筛选条件选出五张图，就找到了资本主义话语。改变起点，数目仍是五，第五张却换了（[`Discourse · seedMatters`](../experiments/cross-case/Discourse.lean#L55)）。

**转到报告时，保持什么不动？** 这是一个新模型。删掉某份具体报告，另一份仍能呈现同一档案。把所有候选都限制在档案内部，才会失去这项能力（[`Boundary · deletionTest`](../experiments/enunciation/Boundary.lean#L47)）。在自由生成模型里，固定档案、允许后来引用一起更名，两份精确呈现可以互换。再固定一条指向甲的回应，互换即告失败（[`Replacement · orbit`](../experiments/places/Replacement.lean#L154)、[`Replacement · frozen`](../experiments/places/Replacement.lean#L32)）。

**一个位置，还是两个？** 精确呈现者可以彼此替换，却选不出在一切对称下不动的占据者（[`ArchiveCuts · oneButNoBearer`](../experiments/constitution/ArchiveCuts.lean#L140)）。再往后一层，回应者也能从共同前史中恢复同一档案。两个不相交的类分别都满足位置条件（[`TwoRoles · twoRoles`](../experiments/constitution/TwoRoles.lean#L101)）。要求前史最小是额外的选择原则。

[四话语与四面体原图](places.zh.md) · [例外与全体的两种位置](constitution.zh.md)

## 3　为什么昨天那张表又出现了？

```mermaid
flowchart TD
  A["相互规定"] --> B["换个开头能否抵达同一结尾？"]
  B --> C["缺一角时唯一的第三种分组"]
  C --> D["出版后排位矛盾"]
  E["任意合格的第三项"] --x D
  E -.-> F["欲望之因？"]
```

| 同一张表 | 第一列 | 第二列 |
|---|:---:|:---:|
| 第一行 | 初识 | 争吵 |
| 第二行 | 空 | 告别 |

**读作开头与结尾。** 行是开头，列是结尾。从第一行出发，改用第二个开头还能保住结尾吗？若实际抵达第一列，答案为否。若抵达第二列，答案为是。[`Routes · reciprocity`](../experiments/retroactivity/Routes.lean#L66) 用 [`Reciprocity · anchored`](../experiments/constitution/Reciprocity.lean#L56) 证明，能否预先回答所有这类问题，等价于每个已知可行的格子是否只属于一组相互规定的解。每格都唯一仍可有多个全局解。

**读作原著与电影。** 行、列各是一个媒介的两种处理方式。第三项只能用两者已有的区分，还得指出两部作品各自遗漏的一处区别。假定两部作品各自区分过对方合并的场景。在二值模型里，恰好当上一段的预先判准失败时，候选分组唯一，允许交换名称（[`Third · unique`](../experiments/virtual/Third.lean#L109)）。缺角时，这个弱要求已经迫使第三项保留全部分歧（[`Third · enough`](../experiments/virtual/Third.lean#L59)），因而合并双方都区分的初识和告别（[`Disagreement · cost`](../experiments/virtual/Disagreement.lean#L73)）。允许三种处理方式就有反例（[`Adaptation · moreLabels`](../experiments/virtual/Adaptation.lean#L42)）。

**出版两次试试。** 这里出版只改变谁能做下一次比较的材料。要求每个候选都严格优于两部材料。缺角时，出版第三项就会破坏一致评分（[`Publication · publication`](../experiments/virtual/Publication.lean#L80)）。四格填满，固定两部旧作，换一个候选出版，结果可以相反（[`Publication · fork`](../experiments/virtual/Publication.lean#L145)）。在这个三件作品的书架上，能否保持排序恰好取决于能否从另外两件恢复任一旧作（[`Publication · criterion`](../experiments/virtual/Publication.lean#L104)）。

**新形式和欲望之因。** 旧作至多切换一次，两部的切点错开时，合格答案必定超出旧语法（[`OneTurn · weaker`](../experiments/virtual/OneTurn.lean#L72)）。让全部这种旧作都可取用，有限次重写恰好得到最终停止切换的序列（[`Rewrites · grammar`](../experiments/virtual/Rewrites.lean#L99)）。解释一个标准如何出现，还没有解释它为何引起欲望。[B05](../cases/b05-object-cause/SOURCE.md) 的唱片实验提示了一个风险。所有旧试次都相符的两种解释，换一次陈列就会分开（[`Desire · observationalTie`](../experiments/cross-case/Desire.lean#L42)）。

[反事实与乐句](retroactivity.zh.md) · [齐泽克的例子与出版实验](virtual.zh.md)

## 4　一次行动能替自己制造证据吗？

```mermaid
flowchart TD
  A["一次言说"] --> B["新出现的回应机会"]
  B --> C["分支可以永远分开"]
  C --> D["失去的开头仍能被重读"]
  B -.-> P["三囚犯的起步"]
  P --> Q["谁看见谁停下？"]
  Q -.-> H["必须抢先断言吗？"]
```

**言说如何打开回应。** 说两次「我喜欢你」，同样的话允许不同的指名回应（[`Consequences · sameWords`](../experiments/dire-dit/Consequences.lean#L89)）。只记录内容，可能恢复旧档案却预测不了回应。参见 [`Reference · originalIff`](../experiments/dire-dit/Reference.lean#L48) 与 [`Consequences · tradeoff`](../experiments/dire-dit/Consequences.lean#L97)。对固定的观察方式，若要让筛选旧状态在所有输入集合上模拟行动，恰好要求每次合规行动都不改变观察结果（[`Enacting · criterion`](../experiments/dire-dit/Enacting.lean#L20)）。

**事件与重读。** 固定事件，只改是否允许汇合，就能把一个仍可收录的回应变成永久排除的分支（[`Reentry · contrast`](../experiments/dire-dit/Reentry.lean#L68)）。让每版都能重选结尾规则，对「换个开头也能得到这一版的结尾吗」可以形成任意有限的答案序列，而错过的开头仍然没有发生（[`OldOpening · arbitraryAfterLoss`](../experiments/retroactivity/OldOpening.lean#L104)）。同一场演奏本身恢复不了反事实规则（[`Refrain · indistinguishable`](../experiments/retroactivity/Refrain.lean#L111)）。若要区分原本可互换的备用乐句，两种乐句不够，三种已经足够（[`Distinction · twoInsufficient`](../experiments/retroactivity/Distinction.lean#L58)、[`Distinction · threeSuffice`](../experiments/retroactivity/Distinction.lean#L81)）。[B02](../cases/b02-retroactive-punctuation/RERUN.md) 另给出界限。固定语法时，句末保留的读法在前缀阶段已属可能（[`Earlier · noNewRole`](../experiments/retroactivity/Earlier.lean#L40)）。

**三囚犯是独立检验。** 起步本身没有透露准备回答的颜色。第二次停顿能否成为证据，取决于第一次停顿是否被另一个随后停顿的人看见（[`D01 · criterion`](../cases/d01-logical-time/interpretations/suspensions/Model.lean#L90)）。人人都同时停而且彼此可见时，效果恰好退回公开轮次的颜色筛选（[`D01 · publicCollapse`](../cases/d01-logical-time/interpretations/suspensions/Model.lean#L208)）。这条验证路径容许先动身后确定。要推出必须抢先，还得排除等待或其他路径。两种模型之间目前没有这种推导。

[三个日常思想实验](dire-dit.zh.md) · [拉康的原题与模型的距离](../cases/d01-logical-time/GAP.md)

## 四个可以亲手拆掉的前提

- 从 [A07](../cases/a07-signifier-represents/SOURCE.md) 的两行例子中删去第一个能指，第二个仍然足够（[`BlindSpots · secondSuffices`](../experiments/cross-case/BlindSpots.lean#L14)）。
- 在 [A02](../cases/a02-masculine-exception/SOURCE.md) 只保留满足者名单，就区分不了取假与未定义（[`FunctionGap · positiveAlone`](../experiments/constitution/FunctionGap.lean#L34)）。改用阶段语义也救不了同域的全称和域内反例（[`Exception · noMalePair`](../experiments/cross-case/Exception.lean#L8)）。
- 把 [A03](../cases/a03-sexual-nonrapport/RERUN.md) 的一一配对放宽成任意关系，独立改名下的稳定关系只剩空与全连（[`Relations · classify`](../experiments/cross-case/Relations.lean#L33)）。
- 在 [C06](../cases/c06-borromean/RERUN.md) 把「有一种拆法」加强为「谁都能先拆」，满足全部条件的二元等待图从两张变成零张（[`C06 · all64`](../cases/c06-borromean/interpretations/directed-release/Model.lean#L121)、[`Freedom · noStrongLock`](../experiments/cross-case/Freedom.lean#L21)）。
