# Connections · How far does an inference travel?

[Home](../README.en.md) · [简体中文](connections.zh.md) · [Verdict map](verdicts.en.md) · [Experiment index](../experiments/README.md)

**Follow solid arrows for proofs, crosses for failed inferences and dotted arrows for open questions.** The text beneath each diagram spells out the assumptions. A solid link can carry a construction from one model into another. Whether its two philosophical readings go together remains open to challenge.

## 1　What goes missing each time?

```mermaid
flowchart TD
  H["Half-saying · a gap on each page"] --> K["The not-all at finite stages"]
  H --x U["One permanent omission"]
  H --> L["Read all finite pages"]
  L --> S["Record the reading as an act"]
  S -.-> G["Can it guarantee truth?"]
```

**From half-saying to the not-all.** In [A06](../cases/a06-half-said-truth/RERUN.md) a gloss can reveal how an earlier utterance was used. The gloss has a use of its own. Extend the sequence indefinitely and [`HalfSaying · exactlyWhen`](../experiments/cross-case/HalfSaying.lean#L69) tells us exactly when each use becomes recoverable. Read “recoverable on this page” through the stage semantics of [001](../cases/not-all/README.md). Then [`HalfSaying · pair`](../experiments/cross-case/HalfSaying.lean#L79) gives both no exception and the not-all. Each item is recoverable one page later, ruling out a permanent omission. Identifying recoverability with the phallic function would require a separate textual argument.

**Change one condition.** Let an observer at ω see all finite pages at once. [`HalfSaying · limitChangesPair`](../experiments/cross-case/HalfSaying.lean#L137) changes the verdict. Count the reading itself as an event and [`Omega · atLimit`](../experiments/enunciation/Omega.lean#L90) separates seeing all the material from the report being its own material. A report can identify itself uniquely while remaining absent from its own strict past, as [`Acts · selfDescription`](../experiments/enunciation/Acts.lean#L98) shows. Allow a reply to that report and the verdict on exceptions changes again in [`Omega · afterLimit`](../experiments/enunciation/Omega.lean#L97).

**Watch the quantifiers.** With a fixed domain of events, having both no exception and the not-all everywhere is classically equivalent to perpetual extension plus a common future for any two events ([`Provenance · pairIff`](../experiments/enunciation/Provenance.lean#L89)). Separate being present from being used as material and the result becomes [`Whole · globalLink`](../experiments/enunciation/Whole.lean#L65). Quantifying only over events available at that stage can even change when an exception becomes detectable ([`Actual · premature`](../experiments/enunciation/Actual.lean#L63)).

**A catalogue and a guarantee.** If every strictly growing sequence has an upper bound and each event has a successor, some event escapes any countable list and all its entries’ pasts ([`Diagonal · diagonal`](../experiments/enunciation/Diagonal.lean#L35)). Drop either condition and [`Diagonal · finiteStages`](../experiments/enunciation/Diagonal.lean#L65) or [`Diagonal · singleLimit`](../experiments/enunciation/Diagonal.lean#L72) supplies a countable model. For the question of authority in [003](../cases/no-meta-guarantor/COMPARE.md), [`Authority · independence`](../experiments/enunciation/Authority.lean#L94) separates an outside position from a single guarantor. Even a complete record would need a further argument to guarantee truth.

[Source notes on Science and Truth and L’Étourdit, in Chinese](enunciation.zh.md)

## 2　If the names disappear, do the places remain?

```mermaid
flowchart TD
  F["Four discourse grids"] --> R["Identify places by arrows"]
  R --x T["Every arrow means strictly earlier"]
  R -.-> P["Can occupants switch places?"]
  A["Fix the archive"] --> P
  P --> Q["Fix a later reply too"]
```

**From slots to arrows.** [A04](../cases/a04-four-discourses/SOURCE.md) fixes the cyclic order of the letters. [A05](../cases/a05-analyst-discourse/SOURCE.md) separates the speaker from the dominant position. Add the five arrows from 1972 and erase the names. Only one matching survives between the master and university diagrams ([`Places · masterUniversity`](../experiments/places/Places.lean#L165)). The full six arrows already distinguish the vertices. When cutting an edge, asking for a point with no incoming arrows leaves two options. Requiring every point to retain an outgoing arrow selects one ([`Tetrahedron · whichBreak`](../experiments/places/Tetrahedron.lean#L58)).

**Two tempting mistakes.** Read all five arrows as strict precedence and three steps make an event precede itself ([`Replacement · noStrictReading`](../experiments/places/Replacement.lean#L244)). Elsewhere two filters agree on five diagrams. Does the count identify capitalist discourse? Change the starting grid. The count stays at five while the fifth diagram changes ([`Discourse · seedMatters`](../experiments/cross-case/Discourse.lean#L55)).

**When two reports trade places, what stays fixed?** Here we switch models. Remove a report and another can still present the archive. Restrict candidates to the archive itself and none can do it ([`Boundary · deletionTest`](../experiments/enunciation/Boundary.lean#L47)). In the free model we can exchange two exact presentations while fixing the archive if later references can move too. Fix a particular reply to the first report and the exchange fails ([`Replacement · orbit`](../experiments/places/Replacement.lean#L154), [`Replacement · frozen`](../experiments/places/Replacement.lean#L32)).

**One place or two?** Exact presenters are interchangeable and no occupant stays fixed under every symmetry ([`ArchiveCuts · oneButNoBearer`](../experiments/constitution/ArchiveCuts.lean#L140)). Move one layer further. Replies too recover the archive from their common past. Two disjoint classes each meet the conditions for a role ([`TwoRoles · twoRoles`](../experiments/constitution/TwoRoles.lean#L101)). Choosing the least past adds a selection principle.

[Discourse diagrams and the tetrahedron](places.zh.md) · [Two roles and one archive](constitution.zh.md)

## 3　Why does the same table keep coming back?

```mermaid
flowchart TD
  A["Reciprocal determination"] --> B["Another opening, same ending?"]
  B --> C["A missing corner forces one grouping"]
  C --> D["Publication breaks the ranking"]
  E["Any admissible third"] --x D
  E -.-> F["Cause of desire?"]
```

| One table | First column | Second column |
|---|:---:|:---:|
| First row | First meeting | Argument |
| Second row | Empty | Farewell |

**Read it as openings and endings.** Rows are openings, columns endings. Starting in the first row, could the second opening have kept the ending? No in the first column, yes in the second. [`Routes · reciprocity`](../experiments/retroactivity/Routes.lean#L66) uses [`Reciprocity · anchored`](../experiments/constitution/Reciprocity.lean#L56) to prove that all such questions can be answered in advance exactly when each occupied cell belongs to just one mutually determined pair of sets. Uniqueness at each cell still allows several global solutions.

**Read it as a novel and its film.** Each medium has two treatments. A third standard can draw only on their joint distinctions and must expose an omission in each. Assume each work distinguishes scenes the other merges. With two labels, the third grouping is unique up to renaming precisely when the advance test above fails ([`Third · unique`](../experiments/virtual/Third.lean#L109)). A missing corner forces the weak criterion to preserve every disputed contrast ([`Third · enough`](../experiments/virtual/Third.lean#L59)). The price is merging the first meeting and farewell, which both works distinguished ([`Disagreement · cost`](../experiments/virtual/Disagreement.lean#L73)). Allow three labels and this price disappears ([`Adaptation · moreLabels`](../experiments/virtual/Adaptation.lean#L42)).

**Publish twice.** Publication only changes which works can enter the next comparison. Require every candidate to rank above both its inputs. With a corner missing, publication breaks the ranking ([`Publication · publication`](../experiments/virtual/Publication.lean#L80)). Fill all four cells, keep both originals fixed and the outcome can flip with the candidate selected ([`Publication · fork`](../experiments/virtual/Publication.lean#L145)). On a shelf of three works the obstruction is precisely the recoverability of either original from the other two ([`Publication · criterion`](../experiments/virtual/Publication.lean#L104)).

**A new form and a cause of desire.** When the old grammar permits only one switch, distinct switch points force an answer outside that grammar ([`OneTurn · weaker`](../experiments/virtual/OneTurn.lean#L72)). Starting with all such works, finite rewriting generates exactly the sequences that eventually settle ([`Rewrites · grammar`](../experiments/virtual/Rewrites.lean#L99)). Explaining how a standard arises leaves open why anyone would desire it. The record collector in [B05](../cases/b05-object-cause/SOURCE.md) offers a warning. Two explanations that agree on all previous trials part company on a new display ([`Desire · observationalTie`](../experiments/cross-case/Desire.lean#L42)).

[Counterfactuals and musical phrases](retroactivity.zh.md) · [Žižek’s example and the publication test](virtual.zh.md)

## 4　Can an act produce evidence for itself?

```mermaid
flowchart TD
  A["An utterance"] --> B["A newly available reply"]
  B --> C["Branches can stay apart"]
  C --> D["Revisit a lost opening"]
  B -.-> P["Prisoners set out"]
  P --> Q["Who saw whom hesitate?"]
  Q -.-> H["Must they act in haste?"]
```

**An utterance opens a reply.** Say “I love you” twice. Identical words can invite different replies addressed to a specific occurrence ([`Consequences · sameWords`](../experiments/dire-dit/Consequences.lean#L89)). A record can recover the old archive yet fail to predict which replies become possible. See [`Reference · originalIff`](../experiments/dire-dit/Reference.lean#L48) and [`Consequences · tradeoff`](../experiments/dire-dit/Consequences.lean#L97). For a fixed observation, filtering old states can simulate acting across all sets of inputs exactly when each permitted action leaves the observation unchanged ([`Enacting · criterion`](../experiments/dire-dit/Enacting.lean#L20)).

**Events and later readings.** Keep the events and change only whether branches may merge. A reply that could still enter the record can become permanently excluded ([`Reentry · contrast`](../experiments/dire-dit/Reentry.lean#L68)). Allow a fresh ending rule for each revision. “Could the other opening have led to this version’s ending?” can then take any finite sequence of yes and no answers while the other opening stays lost ([`OldOpening · arbitraryAfterLoss`](../experiments/retroactivity/OldOpening.lean#L104)). One performance alone cannot recover the counterfactual rule ([`Refrain · indistinguishable`](../experiments/retroactivity/Refrain.lean#L111)). To distinguish once interchangeable alternative motifs, two motifs fall short and three suffice ([`Distinction · twoInsufficient`](../experiments/retroactivity/Distinction.lean#L58), [`Distinction · threeSuffice`](../experiments/retroactivity/Distinction.lean#L81)). [B02](../cases/b02-retroactive-punctuation/RERUN.md) sets a limit. In a fixed grammar any reading surviving the end was possible at the prefix ([`Earlier · noNewRole`](../experiments/retroactivity/Earlier.lean#L40)).

**The prisoners are a separate test.** Setting out leaves the intended answer undisclosed. A later hesitation becomes evidence when the person who pauses saw the other hesitate earlier ([`D01 · criterion`](../cases/d01-logical-time/interpretations/suspensions/Model.lean#L90)). Unanimous public pauses filter the colours exactly as public deadlines do ([`D01 · publicCollapse`](../cases/d01-logical-time/interpretations/suspensions/Model.lean#L208)). This path allows action before certainty. Proving the need for haste would require ruling out waiting and other paths. There is no such derivation between these models yet.

[Three everyday thought experiments](dire-dit.zh.md) · [Where the prisoner models leave Lacan’s text](../cases/d01-logical-time/GAP.md)

## Four assumptions you can remove

- Delete the first signifier from the two [A07](../cases/a07-signifier-represents/SOURCE.md) examples. The second still suffices ([`BlindSpots · secondSuffices`](../experiments/cross-case/BlindSpots.lean#L14)).
- Keep only the positive cases in [A02](../cases/a02-masculine-exception/SOURCE.md). False and undefined become indistinguishable ([`FunctionGap · positiveAlone`](../experiments/constitution/FunctionGap.lean#L34)). A stage semantics still cannot reconcile a universal with an internal exception ([`Exception · noMalePair`](../experiments/cross-case/Exception.lean#L8)).
- Relax the bijection in [A03](../cases/a03-sexual-nonrapport/RERUN.md) to an arbitrary relation. Under independent relabellings only the empty and full relations survive ([`Relations · classify`](../experiments/cross-case/Relations.lean#L33)).
- Strengthen “there is a removal order” in [C06](../cases/c06-borromean/RERUN.md) to “either survivor can go first”. The number of pairwise waiting graphs satisfying all conditions falls from two to zero ([`C06 · all64`](../cases/c06-borromean/interpretations/directed-release/Model.lean#L121), [`Freedom · noStrongLock`](../experiments/cross-case/Freedom.lean#L21)).
