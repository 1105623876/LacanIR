# 判决地图 · 哪些推论经得住检验？

[首页](../README.md) · [English](verdicts.en.md) · [研究关系图](connections.zh.md) · [案例索引](../cases/README.md) · [复现](verification/README.md)

**判决只针对这一行的推论。** 同一页原文可以支持几种互相冲突的读法。点左栏追查文本和解释，点右栏的定理名直接读 Lean。先看跨案例实验，再按主题查阅全部 25 案。

**✓ 有条件成立**　写明假设后可以证明。　**✗ 有反例**　至少一个合规模型使推论失败。

**≈ 证据不足**　相同记录容许不同答案。　**? 尚待解释**　已经建模的部分还没回答原问题。

## 从跨案例实验读起

| 待检验的命题 | 判决 | 决定结果的那一步 · Lean 证明 |
|---|---|---|
| [「有人信 P」成为共同信念，就真的有人信吗？](belief.zh.md) | **✗ 有反例** | 两人都确信 P 假，各自确信对方信 P。任意多层的相互归信仍允许这个错误。 [`eachDefers`](../experiments/belief/Supposition.lean#L37) · [`unnamedCommon`](../experiments/belief/Supposition.lean#L56) |
| [最先公开说「我不信」的人能最后才退出吗？](belief.zh.md) | **✓ 有条件成立** | 三人都不信。公开一句真话后，只有说话者还认为另外两人中多半有人信。 [`persistence`](../experiments/belief/Ritual.lean#L105) · [`lastToStop`](../experiments/belief/Ritual.lean#L130) |
| [必须知道对方没看穿我，才能从沉默中得到答案吗？](silence.zh.md) | **✓ 有条件成立** | 校对员只为避免错印才付费提异议。只要编辑还不能排除对方看穿了试探，错稿也可能换来沉默。 [`mustKnowIgnorance`](../experiments/silence/Warnings.lean#L78) · [`hidden`](../experiments/silence/Warnings.lean#L99) |
| [越早坦白，双方最后知道得越多吗？](silence.zh.md) | **✗ 有反例** | 先坦白会改变出错时的回应。后坦白，双方最后都能知道答案。 [`earlyOnlyOne`](../experiments/silence/Disclosure.lean#L64) · [`bothLater`](../experiments/silence/Disclosure.lean#L48) |
| [每次都有遗漏，必有一件事永远说不出吗？](cross-case.zh.md) | **✗ 有反例** | 第 n 页恰能还原编号小于 n 的用途。每页都漏掉自身的用途，每项却都能在下一页读到。 [`exactlyWhen`](../experiments/cross-case/HalfSaying.lean#L69) · [`pair`](../experiments/cross-case/HalfSaying.lean#L79) |
| [什么条件下能逃出任何可数清单？](enunciation.zh.md) | **✓ 有条件成立** | 每次都能继续，且每条严格递增的可数链都有上界，就能构造出清单及其全部前史都遗漏的发生。自然数链说明仅有后继不够。 [`diagonal`](../experiments/enunciation/Diagonal.lean#L35) · [`finiteStages`](../experiments/enunciation/Diagonal.lean#L65) |
| [抹去坐标，位置就分不清了吗？](places.zh.md) | **✗ 有反例** | 五箭头图只允许一种对应。完整六箭头图已经能区分四点。米兰图只留四步循环时，任何点都可以被转到别处。 [`rigid`](../experiments/places/Places.lean#L46) · [`sixRigid`](../experiments/places/Tetrahedron.lean#L46) · [`milanFlat`](../experiments/places/Places.lean#L228) |
| [呈现同一份档案的两次报告可以互换吗？](places.zh.md) | **✓ 有条件成立** | 在自由生成模型中，允许连同后续引用一起更名就可以。固定对甲那次报告的特定回应，乙便不能替换甲。 [`orbit`](../experiments/places/Replacement.lean#L154) · [`frozen`](../experiments/places/Replacement.lean#L32) |
| [同一份档案只确定一个位置吗？](constitution.zh.md) | **✗ 有反例** | 若有恰好呈现它的报告，直接呈现与再回应一次形成两个不相交的类，分别都能恢复它。要求前史最小才选出第一类。 [`twoRoles`](../experiments/constitution/TwoRoles.lean#L101) · [`selection`](../experiments/constitution/TwoRoles.lean#L113) |
| [永远能往前走，曾有的路就始终都能走吗？](dire-dit.zh.md) | **✗ 有反例** | 保留同一批事件，改变分支能否汇合。不能汇合时，那一次没走的分支可以永远进不了后来的材料。 [`alwaysReply`](../experiments/dire-dit/Reentry.lean#L41) · [`contrast`](../experiments/dire-dit/Reentry.lean#L68) |
| [错过的一次开头，后来还能反复被判断为「本来可以」吗？](retroactivity.zh.md) | **✓ 有条件成立** | 每一版都能重选结尾规则，问的是能否达到这一版的结尾。任何有限的是非序列都可实现，那一次开头仍然没有发生。 [`lost`](../experiments/retroactivity/OldOpening.lean#L28) · [`arbitraryAfterLoss`](../experiments/retroactivity/OldOpening.lean#L104) |
| [想象中的小说出版后，必然失去优越地位吗？](virtual.zh.md) | **✗ 有反例** | 同一对作品有两个合格候选。一个出版后令评分矛盾，另一个仍容许一致评分。关键在新作与一部旧作能否恢复另一部。 [`criterion`](../experiments/virtual/Publication.lean#L104) · [`fork`](../experiments/virtual/Publication.lean#L145) |

## 全体与例外

| 待检验的命题 | 判决 | 决定结果的那一步 · Lean 证明 |
|---|---|---|
| [001 · 「无例外」和「非全」能同时成立吗？](../cases/not-all/README.md) | **✓ 有条件成立** | 在可延伸的阶段中，每项迟早得到确认，每个有限阶段又总有未定项。同域经典直译发生矛盾。 [`pair`](../cases/not-all/interpretations/constructive-kripke/Model.lean#L113) · [`incompatible`](../cases/not-all/interpretations/classical-literal/Model.lean#L11) |
| [A01 · 没有外部封签，终点就一定不明确吗？](../cases/a01-boundary-exception/README.md) | **✗ 有反例** | 一棵树的最后一个空位填完，终点就确定了。允许并列新树，同一前缀又能延长。 [`oneTreeVsForest`](../cases/a01-boundary-exception/interpretations/open-prefix-tree/Model.lean#L208) |
| [A02 · 改用阶段语义，能让全称与域内反例共存吗？](../cases/a02-masculine-exception/README.md) | **✗ 有反例** | 同域同谓词时，拿见证代入全称就会冲突。把函数未定义和取假值分开会改变问题。 [`noMalePair`](../experiments/cross-case/Exception.lean#L8) · [`falseDefaultFails`](../cases/a02-masculine-exception/interpretations/domain-and-default/Model.lean#L48) |
| [A03 · 有一一配对，就有一种不依赖命名的配法吗？](../cases/a03-sexual-nonrapport/README.md) | **✗ 有反例** | 无标记时只交换右边就能破坏任何配对。容许多值关系后，全连也能保持不变。 [`existsButNotInvariant`](../cases/a03-sexual-nonrapport/interpretations/equivariant-pairing/Model.lean#L98) · [`classify`](../experiments/cross-case/Relations.lean#L33) |

## 话语与担保

| 待检验的命题 | 判决 | 决定结果的那一步 · Lean 证明 |
|---|---|---|
| [002 · 箭头画成环，就能一直走吗？](../cases/capitalist-discourse/README.md) | **✗ 有反例** | 四枚筹码，每步花一枚。四步后回到同一个位置，却再也走不了。保留筹码就能一直走。 [`diagramInsufficient`](../cases/capitalist-discourse/comparison/Separation.lean.inc#L1) · [`spendNoInfinite`](../cases/capitalist-discourse/interpretations/depleting-loop/Results.lean.inc#L43) |
| [003 · 没有场外担保者，内部就一定有无人担保的句子吗？](../cases/no-meta-guarantor/README.md) | **✗ 有反例** | 两个封闭场所都只准自己的言说作保。一个逐条有保证，另一个留有缺口。逐条都有也不必有统一担保者。 [`split`](../cases/no-meta-guarantor/interpretations/only-own-enunciation/Witnesses.lean.inc#L1) · [`missing`](../cases/no-meta-guarantor/interpretations/only-own-enunciation/Witnesses.lean.inc#L7) |
| [A04 · 四种话语的「四」能从次序推出吗？](../cases/a04-four-discourses/README.md) | **✓ 有条件成立** | 固定格位与四项沿周边的相继次序，所有合法图恰为四种旋转。只检查四步复位会放过原地不动。 [`classify`](../cases/a04-four-discourses/interpretations/fixed-grid/Model.lean#L34) · [`fourDifferentGrids`](../cases/a04-four-discourses/interpretations/fixed-grid/Model.lean#L72) · [`falsePositives`](../cases/a04-four-discourses/interpretations/fixed-grid/Model.lean#L77) |
| [A05 · 只看左上角就能认出分析家话语吗？](../cases/a05-analyst-discourse/README.md) | **✓ 有条件成立** | 在标准图中可以。放宽次序，交换下排便能保留上排和字母清单，却改变结论。 [`cornerSuffices`](../cases/a05-analyst-discourse/interpretations/speaker-and-layout/Model.lean#L40) · [`topRowInsufficient`](../cases/a05-analyst-discourse/interpretations/speaker-and-layout/Model.lean#L82) |

## 言说、能指与意义

| 待检验的命题 | 判决 | 决定结果的那一步 · Lean 证明 |
|---|---|---|
| [A06 · 补充说明总会留下新问题吗？](../cases/a06-half-said-truth/README.md) | **✓ 有条件成立** | 每层说明都容许两种用途，纸面无法恢复末次用途。把末次固定为认真说，整段可以还原。 [`noFiniteClosure`](../cases/a06-half-said-truth/interpretations/nested-use/Model.lean#L186) · [`oneModeCloses`](../cases/a06-half-said-truth/interpretations/nested-use/Model.lean#L195) |
| [A07 · 两行例子能证实两个能指都不可少吗？](../cases/a07-signifier-represents/README.md) | **≈ 证据不足** | 代号和名单读不出主体位置。但代号始终是「七号」，单读「报到」或「缺席」就能答对。 [`noFirstAndPersonRule`](../cases/a07-signifier-represents/interpretations/chain-and-roster/Model.lean#L60) · [`secondSuffices`](../experiments/cross-case/BlindSpots.lean#L14) |
| [B02 · 后来才定下意义，读者就一定改过口吗？](../cases/b02-retroactive-punctuation/README.md) | **✗ 有反例** | 读到「他在研究所」可先不表态。终判相同的两人中只有一人改口。若强制先表态又要求两句都答对，至少改一次。 [`sameEndDifferentHistory`](../cases/b02-retroactive-punctuation/interpretations/public-commitment/Model.lean#L144) · [`forcedCorrectRevises`](../cases/b02-retroactive-punctuation/interpretations/public-commitment/Model.lean#L104) |
| [B04 · 知道读过哪些词和最后一页，能分清浏览与替换吗？](../cases/b04-metaphor-metonymy/README.md) | **≈ 证据不足** | 「作家 → 笔 → 作家」可以只读，也能改写主语再改回。两种记录的焦点和终页相同。 [`roundTrip`](../cases/b04-metaphor-metonymy/interpretations/cursor-and-slot/Model.lean#L99) |

## 主体、欲望与选择

| 待检验的命题 | 判决 | 决定结果的那一步 · Lean 证明 |
|---|---|---|
| [B01 · 镜中表现相同，能判断撤镜后会不会迁移吗？](../cases/b01-mirror-stage/README.md) | **≈ 证据不足** | 两种策略在镜前始终一致。在反向画面和足够支撑下，换未练过的膝盖才区分得开。 [`matchedHistory`](../cases/b01-mirror-stage/interpretations/offline-transfer/Model.lean#L85) · [`exactSeparation`](../cases/b01-mirror-stage/interpretations/offline-transfer/Model.lean#L100) |
| [B03 · 水喝到了，就能判定请求已经得到回应吗？](../cases/b03-need-demand-desire/README.md) | **✗ 有反例** | 同样解渴，可以有人坐下陪伴，也可以没有。交换两个选项的左右位置还能排除只选左边的解释。 [`supplyDoesNotSettle`](../cases/b03-need-demand-desire/interpretations/reversed-offers/Model.lean#L25) · [`exactCriterion`](../cases/b03-need-demand-desire/interpretations/reversed-offers/Model.lean#L45) |
| [B05 · 选中了同一张唱片，就能认出欲望之因吗？](../cases/b05-object-cause/README.md) | **≈ 证据不足** | 先给再版会分出两类人。即使旧试次能还原两项固定诉求，另一套规则仍能通过全部旧试次。 [`targetInsufficient`](../cases/b05-object-cause/interpretations/substitute-first/Model.lean#L48) · [`observationalTie`](../experiments/cross-case/Desire.lean#L42) |
| [B06 · 选了甲，怎么还会失去甲？](../cases/b06-alienation-forced-choice/README.md) | **✓ 有条件成立** | 在只能删除的模型里，选甲后失甲恰好因为甲依赖已放弃的乙核心。去掉依赖，两种选择都可完整保留所选内容。 [`lossesByEdge`](../cases/b06-alienation-forced-choice/interpretations/dependency-pruning/Model.lean#L57) · [`detachedKeepsBothOptionsIntact`](../cases/b06-alienation-forced-choice/interpretations/dependency-pruning/Model.lean#L64) |
| [B07 · 两个缺都在场，能看出谁在回应谁吗？](../cases/b07-separation-lack/README.md) | **≈ 证据不足** | 先后次序和涉及的两个位置都可以不变，探问方向仍可倒转。 [`controlledContrast`](../cases/b07-separation-lack/interpretations/directed-probe/Model.lean#L71) · [`noUnlabelledRule`](../cases/b07-separation-lack/interpretations/directed-probe/Model.lean#L86) |

## 移情、重复与回返

| 待检验的命题 | 判决 | 决定结果的那一步 · Lean 证明 |
|---|---|---|
| [C01 · 知道位置与完整答复，能推出谁被点名为知者吗？](../cases/c01-subject-supposed-to-know/README.md) | **≈ 证据不足** | 答复完全一样，可以点名在场者，也可以不点名。把提名留作独立变量，就已造成这种差异。 [`noEndorsementReader`](../cases/c01-subject-supposed-to-know/interpretations/position-and-attribution/Model.lean#L44) · [`attribution`](../experiments/cross-case/BlindSpots.lean#L56) |
| [C02 · 每两次都共享一个关口，就有贯穿整段的关口吗？](../cases/c02-repetition-not-reproduction/README.md) | **✗ 有反例** | 三条记录可以两两相交却没有共同项。逐次核查同一批记录，核查次序还会改变何时取得足够证据。 [`allPairsStillFail`](../cases/c02-repetition-not-reproduction/interpretations/trajectory-and-evidence/Model.lean#L61) · [`recognitionOrder`](../cases/c02-repetition-not-reproduction/interpretations/trajectory-and-evidence/Model.lean#L164) |
| [C03 · 每种情形都有唯一对象，观察者就能指出它吗？](../cases/c03-anxiety-object/README.md) | **≈ 证据不足** | 在两种情形各有不同答案的模型里，能够辨认恰好取决于线索能否区分这两种情形。 [`oneInEveryWorld`](../cases/c03-anxiety-object/interpretations/observable-witness/Model.lean#L43) · [`exactClue`](../cases/c03-anxiety-object/interpretations/observable-witness/Model.lean#L46) |
| [C04 · 从观众和掌声能看出行动指向谁吗？](../cases/c04-acting-out-address/README.md) | **≈ 证据不足** | 固定观众与反应，改变投递路线，终点就能从无人变成缺席的七号。猜中与否还要另查。 [`routeSwitch`](../cases/c04-acting-out-address/interpretations/stage-route/Model.lean#L53) · [`noUptakeReader`](../cases/c04-acting-out-address/interpretations/stage-route/Model.lean#L94) |
| [C05 · 此刻没有说出，能推断从未进入吗？](../cases/c05-foreclosure-vs-repression/README.md) | **≈ 证据不足** | 遮蔽与拒入都可以留下沉默。若已知属于这两类之一，历史上有没有进入记录就能区分两者。 [`absenceFails`](../cases/c05-foreclosure-vs-repression/interpretations/entry-and-return/Model.lean#L90) · [`recovery`](../cases/c05-foreclosure-vs-repression/interpretations/entry-and-return/Model.lean#L76) |

## 结与修补

| 待检验的命题 | 判决 | 决定结果的那一步 · Lean 证明 |
|---|---|---|
| [C06 · 三件互锁一定需要三元作用吗？](../cases/c06-borromean/README.md) | **✗ 有反例** | 甲等乙、乙等丙、丙等甲。删一件后可依次拆。若要求余下两件谁都能先走，二元等待模型便无解。这里讨论拆解规则。 [`all64`](../cases/c06-borromean/interpretations/directed-release/Model.lean#L121) · [`noStrongLock`](../experiments/cross-case/Freedom.lean#L21) |
| [C07 · 原位与异位修补必定只分两类吗？](../cases/c07-sinthome-repair/README.md) | **✗ 有反例** | 两个异位都允许角色互换，仍可在自环上不同，得到三类。两者都禁自环时恰有两类。 [`threeClasses`](../cases/c07-sinthome-repair/interpretations/roles-without-a-table/Model.lean#L157) · [`noLoopsSuffice`](../cases/c07-sinthome-repair/interpretations/roles-without-a-table/Model.lean#L138) |

## 逻辑时间

| 待检验的命题 | 判决 | 决定结果的那一步 · Lean 证明 |
|---|---|---|
| [D01 · 看见别人先后停顿，我能确定自己是白盘吗？](../cases/d01-logical-time/README.md) | **✓ 有条件成立** | 只把因疑而停当证据。A 看见两白，知道谁能看见谁。恰好当 B 先停、C 看见后也停，或反过来，A 才能确认自己是白色。只记录同一人再停没有新信息。 [`criterion`](../cases/d01-logical-time/interpretations/suspensions/Model.lean#L90) · [`repeatOne`](../cases/d01-logical-time/interpretations/suspensions/Model.lean#L187) |
| [D01 · 主体必须抢先断言才能获得确定性吗？](../cases/d01-logical-time/README.md) | **? 尚待解释** | 本模型中等到全员确定才一起起步，会阻断这条验证路径。它没有证明主体为何要抢先，也没有排除其他路径。 [`anticipation`](../cases/d01-logical-time/interpretations/suspensions/Model.lean#L143) · [`publicCollapse`](../cases/d01-logical-time/interpretations/suspensions/Model.lean#L208) |

下一步可以沿[研究关系图](connections.zh.md)查看证明之间的联系，也可以从[首辑评议](first-series.zh.md)追问哪一步翻译最值得怀疑。
