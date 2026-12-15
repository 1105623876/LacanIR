# Verdict map · Which inferences survive?

[Home](../README.en.md) · [简体中文](verdicts.zh.md) · [Connections](connections.en.md) · [Case index](../cases/README.md) · [Reproduce](verification/README.md)

**Each verdict applies to one inference.** A single passage can support conflicting readings. The question links to the case or research note, mostly in Chinese. Each theorem name leads directly to the Lean proof. The experiments come first, followed by all 25 cases.

**✓ Conditional** means the claim follows under the stated assumptions. **✗ Counterexample** gives an admissible model where the inference fails.

**≈ Underdetermined** means the same evidence fits different answers. **? Open** marks a question the model has yet to answer.

## Start with the experiments

| Question | Verdict | What decides it · Lean proofs |
|---|---|---|
| [If every page misses something, must one thing always be missing?](cross-case.zh.md) | **✗ Counterexample** | Page n recovers exactly the uses numbered below n. It misses its own use. The next page recovers it. [`exactlyWhen`](../experiments/cross-case/HalfSaying.lean#L69) · [`pair`](../experiments/cross-case/HalfSaying.lean#L79) |
| [When can an event escape any countable catalogue?](enunciation.zh.md) | **✓ Conditional** | If every event has a strict successor and every increasing sequence has an upper bound, some event escapes every entry and all their pasts. The natural numbers show why successors alone fall short. [`diagonal`](../experiments/enunciation/Diagonal.lean#L35) · [`finiteStages`](../experiments/enunciation/Diagonal.lean#L65) |
| [Do the places disappear when we erase coordinates?](places.zh.md) | **✗ Counterexample** | The five-arrow diagram admits one alignment. The six-arrow diagram already distinguishes all four vertices. In the Milan cycle alone every vertex can move. [`rigid`](../experiments/places/Places.lean#L46) · [`sixRigid`](../experiments/places/Tetrahedron.lean#L46) · [`milanFlat`](../experiments/places/Places.lean#L228) |
| [Can two presentations of one archive exchange places?](places.zh.md) | **✓ Conditional** | In the free model, yes if later references can move too. Fix a particular reply to the first report and the swap fails. [`orbit`](../experiments/places/Replacement.lean#L154) · [`frozen`](../experiments/places/Replacement.lean#L32) |
| [Does one archive determine just one role?](constitution.zh.md) | **✗ Counterexample** | Given an exact presentation, exact reports and the next layer of replies form disjoint roles. Both recover the archive. Requiring the least past selects the first. [`twoRoles`](../experiments/constitution/TwoRoles.lean#L101) · [`selection`](../experiments/constitution/TwoRoles.lean#L113) |
| [If one can always continue, do all earlier options stay open?](dire-dit.zh.md) | **✗ Counterexample** | Keep the events fixed and vary whether branches can merge. An unchosen event can stay out of every future history even with a reply always available. [`alwaysReply`](../experiments/dire-dit/Reentry.lean#L41) · [`contrast`](../experiments/dire-dit/Reentry.lean#L68) |
| [Can a lost opening repeatedly become one that “could have worked”?](retroactivity.zh.md) | **✓ Conditional** | Allow a new ending rule per revision. Ask about the ending of that version. Any finite string of yes and no answers is possible while the lost opening stays lost. [`lost`](../experiments/retroactivity/OldOpening.lean#L28) · [`arbitraryAfterLoss`](../experiments/retroactivity/OldOpening.lean#L104) |
| [Must the imagined novel lose its privileged place in print?](virtual.zh.md) | **✗ Counterexample** | For the same pair of works, publishing one admissible answer breaks the ranking. Publishing another preserves it. The test is whether the new work and one original can recover the other. [`criterion`](../experiments/virtual/Publication.lean#L104) · [`fork`](../experiments/virtual/Publication.lean#L145) |

## Wholes and exceptions

| Question | Verdict | What decides it · Lean proofs |
|---|---|---|
| [001 · Can there be no exception and still a not-all?](../cases/not-all/README.md) | **✓ Conditional** | On the chain of finite stages each item eventually settles, yet each stage leaves something open. The classical reading on one domain is inconsistent. [`pair`](../cases/not-all/interpretations/constructive-kripke/Model.lean#L113) · [`incompatible`](../cases/not-all/interpretations/classical-literal/Model.lean#L11) |
| [A01 · Must an outside seal fix the end?](../cases/a01-boundary-exception/README.md) | **✗ Counterexample** | Filling the last slot closes a single tree. Allow a forest and the same prefix can grow again. [`oneTreeVsForest`](../cases/a01-boundary-exception/interpretations/open-prefix-tree/Model.lean#L208) |
| [A02 · Does a stage semantics save a universal with an internal counterexample?](../cases/a02-masculine-exception/README.md) | **✗ Counterexample** | The witness still contradicts the universal on the same domain. Leaving a point undefined changes the question. [`noMalePair`](../experiments/cross-case/Exception.lean#L8) · [`falseDefaultFails`](../cases/a02-masculine-exception/interpretations/domain-and-default/Model.lean#L48) |
| [A03 · Does a bijection give a pairing immune to renaming?](../cases/a03-sexual-nonrapport/README.md) | **✗ Counterexample** | With no marks, relabelling the right side alone breaks any pairing. Allow many matches and the complete relation survives. [`existsButNotInvariant`](../cases/a03-sexual-nonrapport/interpretations/equivariant-pairing/Model.lean#L98) · [`classify`](../experiments/cross-case/Relations.lean#L33) |

## Discourse and guarantees

| Question | Verdict | What decides it · Lean proofs |
|---|---|---|
| [002 · Does a cycle guarantee another step?](../cases/capitalist-discourse/README.md) | **✗ Counterexample** | Spend one of four counters per move. The fourth step returns to the start and spends the last counter. Keep the counters and the walk can continue forever. [`diagramInsufficient`](../cases/capitalist-discourse/comparison/Separation.lean.inc#L1) · [`spendNoInfinite`](../cases/capitalist-discourse/interpretations/depleting-loop/Results.lean.inc#L43) |
| [003 · Does excluding outside guarantors leave some claim without a guarantee?](../cases/no-meta-guarantor/README.md) | **✗ Counterexample** | Two closed sites allow only each claim’s own enunciation to vouch for it. One has a gap. The other covers every claim without a single guarantor for all. [`split`](../cases/no-meta-guarantor/interpretations/only-own-enunciation/Witnesses.lean.inc#L1) · [`missing`](../cases/no-meta-guarantor/interpretations/only-own-enunciation/Witnesses.lean.inc#L7) |
| [A04 · Does the order force exactly four discourses?](../cases/a04-four-discourses/README.md) | **✓ Conditional** | Fix the slots and cyclic order of four distinct letters. The four rotations exhaust the possibilities. The identity also passes a mere four-step return test. [`classify`](../cases/a04-four-discourses/interpretations/fixed-grid/Model.lean#L34) · [`fourDifferentGrids`](../cases/a04-four-discourses/interpretations/fixed-grid/Model.lean#L72) · [`falsePositives`](../cases/a04-four-discourses/interpretations/fixed-grid/Model.lean#L77) |
| [A05 · Can the top left identify the analyst’s discourse?](../cases/a05-analyst-discourse/README.md) | **✓ Conditional** | Yes on the standard grids. Drop the order constraint and a swap below preserves the top row and inventory while changing the result. [`cornerSuffices`](../cases/a05-analyst-discourse/interpretations/speaker-and-layout/Model.lean#L40) · [`topRowInsufficient`](../cases/a05-analyst-discourse/interpretations/speaker-and-layout/Model.lean#L82) |

## Speech, signifiers and meaning

| Question | Verdict | What decides it · Lean proofs |
|---|---|---|
| [A06 · Does each explanation leave a new question?](../cases/a06-half-said-truth/README.md) | **✓ Conditional** | If each gloss has two possible uses, its own use escapes the page. Fix the last one as earnest and the entire episode can be recovered. [`noFiniteClosure`](../cases/a06-half-said-truth/interpretations/nested-use/Model.lean#L186) · [`oneModeCloses`](../cases/a06-half-said-truth/interpretations/nested-use/Model.lean#L195) |
| [A07 · Do these two rows establish that both signifiers matter?](../cases/a07-signifier-represents/README.md) | **≈ Underdetermined** | The number and roster fail. But the number is always seven. The second sign alone distinguishes a summons from a recorded absence. [`noFirstAndPersonRule`](../cases/a07-signifier-represents/interpretations/chain-and-roster/Model.lean#L60) · [`secondSuffices`](../experiments/cross-case/BlindSpots.lean#L14) |
| [B02 · Does a late resolution entail an earlier retraction?](../cases/b02-retroactive-punctuation/README.md) | **✗ Counterexample** | A reader can defer judgment at a shared Chinese prefix. Two readers agree at the end but only one revises. Demand an early answer and correctness on both endings, and some revision is forced. [`sameEndDifferentHistory`](../cases/b02-retroactive-punctuation/interpretations/public-commitment/Model.lean#L144) · [`forcedCorrectRevises`](../cases/b02-retroactive-punctuation/interpretations/public-commitment/Model.lean#L104) |
| [B04 · Can a word trail and final page distinguish browsing from substitution?](../cases/b04-metaphor-metonymy/README.md) | **≈ Underdetermined** | On “writer → pen → writer” one reader changes the subject and restores it. Another only looks. The trail and final page coincide. [`roundTrip`](../cases/b04-metaphor-metonymy/interpretations/cursor-and-slot/Model.lean#L99) |

## Subject, desire and choice

| Question | Verdict | What decides it · Lean proofs |
|---|---|---|
| [B01 · Can identical mirror behaviour predict transfer after removal?](../cases/b01-mirror-stage/README.md) | **≈ Underdetermined** | Two policies agree throughout mirror training. A test on an untrained knee separates them with reversal and sufficient physical support. [`matchedHistory`](../cases/b01-mirror-stage/interpretations/offline-transfer/Model.lean#L85) · [`exactSeparation`](../cases/b01-mirror-stage/interpretations/offline-transfer/Model.lean#L100) |
| [B03 · Does receiving water settle whether a request was answered?](../cases/b03-need-demand-desire/README.md) | **✗ Counterexample** | The same drink can come with or without company. Reversing the offers also tests whether a stable choice merely reflects a bias for the left. [`supplyDoesNotSettle`](../cases/b03-need-demand-desire/interpretations/reversed-offers/Model.lean#L25) · [`exactCriterion`](../cases/b03-need-demand-desire/interpretations/reversed-offers/Model.lean#L45) |
| [B05 · Does choosing the same record identify the cause of desire?](../cases/b05-object-cause/README.md) | **≈ Underdetermined** | Offer a reissue first and the seekers diverge. Even when the probes recover two fixed preferences, a different rule can match every old trial. [`targetInsufficient`](../cases/b05-object-cause/interpretations/substitute-first/Model.lean#L48) · [`observationalTie`](../experiments/cross-case/Desire.lean#L42) |
| [B06 · How can choosing A cost you A?](../cases/b06-alienation-forced-choice/README.md) | **✓ Conditional** | Under deletion only, A is lost exactly when it depends on the discarded core of B. Remove the dependencies and either choice survives intact. [`lossesByEdge`](../cases/b06-alienation-forced-choice/interpretations/dependency-pruning/Model.lean#L57) · [`detachedKeepsBothOptionsIntact`](../cases/b06-alienation-forced-choice/interpretations/dependency-pruning/Model.lean#L64) |
| [B07 · Do two visible lacks reveal which answers which?](../cases/b07-separation-lack/README.md) | **≈ Underdetermined** | Chronology and the two positions involved can stay fixed while the direction of the inquiry reverses. [`controlledContrast`](../cases/b07-separation-lack/interpretations/directed-probe/Model.lean#L71) · [`noUnlabelledRule`](../cases/b07-separation-lack/interpretations/directed-probe/Model.lean#L86) |

## Transference, repetition and return

| Question | Verdict | What decides it · Lean proofs |
|---|---|---|
| [C01 · Do a position and a complete answer reveal who was named as knowing?](../cases/c01-subject-supposed-to-know/README.md) | **≈ Underdetermined** | The same answer can accompany a nomination or none. Allowing the nomination to vary independently already creates the gap. [`noEndorsementReader`](../cases/c01-subject-supposed-to-know/interpretations/position-and-attribution/Model.lean#L44) · [`attribution`](../experiments/cross-case/BlindSpots.lean#L56) |
| [C02 · If each pair shares a checkpoint, does one run through the whole sequence?](../cases/c02-repetition-not-reproduction/README.md) | **✗ Counterexample** | Three records can overlap in pairs with no common entry. Even for fixed records, inspection order can change when the evidence becomes sufficient. [`allPairsStillFail`](../cases/c02-repetition-not-reproduction/interpretations/trajectory-and-evidence/Model.lean#L61) · [`recognitionOrder`](../cases/c02-repetition-not-reproduction/interpretations/trajectory-and-evidence/Model.lean#L164) |
| [C03 · If each situation has a unique object, can an observer identify it?](../cases/c03-anxiety-object/README.md) | **≈ Underdetermined** | In the two-world model the correct answers differ. Identification is possible exactly when the clue distinguishes the worlds. [`oneInEveryWorld`](../cases/c03-anxiety-object/interpretations/observable-witness/Model.lean#L43) · [`exactClue`](../cases/c03-anxiety-object/interpretations/observable-witness/Model.lean#L46) |
| [C04 · Does audience feedback reveal the addressee of an act?](../cases/c04-acting-out-address/README.md) | **≈ Underdetermined** | Keep the audience and reactions fixed. Rerouting can give an act with no recipient an absent addressee, number seven. Whether anyone guessed correctly is a further question. [`routeSwitch`](../cases/c04-acting-out-address/interpretations/stage-route/Model.lean#L53) · [`noUptakeReader`](../cases/c04-acting-out-address/interpretations/stage-route/Model.lean#L94) |
| [C05 · Can present silence tell us that something never entered?](../cases/c05-foreclosure-vs-repression/README.md) | **≈ Underdetermined** | Masking and refused entry can both end in silence. Given these two alternatives, a record of prior entry distinguishes them. [`absenceFails`](../cases/c05-foreclosure-vs-repression/interpretations/entry-and-return/Model.lean#L90) · [`recovery`](../cases/c05-foreclosure-vs-repression/interpretations/entry-and-return/Model.lean#L76) |

## Knots and repair

| Question | Verdict | What decides it · Lean proofs |
|---|---|---|
| [C06 · Does a three-way lock require a ternary interaction?](../cases/c06-borromean/README.md) | **✗ Counterexample** | A waits for B, B for C, C for A. Any cut allows an ordered release. Require either survivor to go first after every cut and no pairwise waiting graph works. This test concerns removal rules. [`all64`](../cases/c06-borromean/interpretations/directed-release/Model.lean#L121) · [`noStrongLock`](../experiments/cross-case/Freedom.lean#L21) |
| [C07 · Must repairs at the original site and elsewhere form exactly two classes?](../cases/c07-sinthome-repair/README.md) | **✗ Counterexample** | Both off-site repairs allow a role swap, yet different self-loops can yield three classes. Forbid loops in both and exactly two classes remain. [`threeClasses`](../cases/c07-sinthome-repair/interpretations/roles-without-a-table/Model.lean#L157) · [`noLoopsSuffice`](../cases/c07-sinthome-repair/interpretations/roles-without-a-table/Model.lean#L138) |

## Logical time

| Question | Verdict | What decides it · Lean proofs |
|---|---|---|
| [D01 · Can seeing others hesitate settle the colour of my disk?](../cases/d01-logical-time/README.md) | **✓ Conditional** | Pauses require live doubt. A sees two white disks and knows the sightlines. A can infer white exactly when B pauses, C sees it and later pauses, or conversely. Repeating just one person’s pause adds nothing. [`criterion`](../cases/d01-logical-time/interpretations/suspensions/Model.lean#L90) · [`repeatOne`](../cases/d01-logical-time/interpretations/suspensions/Model.lean#L187) |
| [D01 · Must a subject assert before certainty is possible?](../cases/d01-logical-time/README.md) | **? Open** | Requiring everyone to know before setting out blocks this route to verification. The model neither explains the urgency to act nor rules out other routes. [`anticipation`](../cases/d01-logical-time/interpretations/suspensions/Model.lean#L143) · [`publicCollapse`](../cases/d01-logical-time/interpretations/suspensions/Model.lean#L208) |

Follow the [connections](connections.en.md) to see how the results depend on one another, or read [the first collection’s review](first-series.zh.md) in Chinese.
