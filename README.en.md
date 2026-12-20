# LacanIR

[简体中文](README.md) · **English**　 /　 [Verdict map](docs/verdicts.en.md) · [Connections](docs/connections.en.md) · [Cases](cases/README.md) · [Experiments](experiments/README.md) · [Reproduce](docs/verification/README.md) · [MITNC-1.0](LICENSE)

> We do not aim to prove Jacques Lacan right. We aim to make Lacan formally disputable in Lean 4.

**If every utterance leaves something unsaid, must there be one thing we can never say?**

“I agree.” Was that assent, irony, or just an example? Add a page explaining how the remark was used. The explanation itself might be offered in earnest or as another example.

| What you have read | Use of the first remark | Use of page one | Use of page two |
|---|:---:|:---:|:---:|
| The first remark | Open | — | — |
| Page one | Known | Open | — |
| Page two | Known | Known | Open |

Keep adding pages. Every row has a gap. Follow any one column down and its gap gets filled.

<details>
<summary><b>What if you could read all the finite pages at once?</b></summary>

As an observer of the entire record you can recover every earlier use. Now say “I’ve read it all.” That report is another event whose use calls for an explanation. Which events belong to the question has changed.

[Two readings of half-saying](cases/a06-half-said-truth/README.md) · [Finite pages](experiments/cross-case/HalfSaying.lean#L69) · [Count the act of reporting](experiments/enunciation/Omega.lean#L90)

</details>

### When do two reports stop being interchangeable?

Yesterday you and I each submitted a report presenting the same archive. Today someone says, “I meant the one **you** submitted.” Can we still swap the reports?

<details>
<summary><b>Try holding that reply fixed</b></summary>

Fix the archive but let later references move with the reports. The swap works. Hold that particular reply to your report fixed as well and the swap fails. A later remark can distinguish two earlier positions that used to be interchangeable.

[Thought experiment](docs/places.zh.md) · [Allow the swap](experiments/places/Replacement.lean#L154) · [Fix the reply](experiments/places/Replacement.lean#L32)

</details>

### Should the better novel remain unwritten?

A disappointing film sends you straight to the bookshop. The novel lets you down too. Even the original author never wrote the book you imagined in the cinema.

<details>
<summary><b>Write it, then give it to another reader</b></summary>

The novel groups three scenes as `001`. The film groups them as `011`. With only two treatments, a rewrite that captures a distinction each work missed must give `010`, up to swapping the labels. Give the film and the rewrite to another reader. By the same rule the missing book is now the original.

That defeats the idea that the third work always ranks higher. A fourth scene lets us construct a candidate that can still consistently rank above both originals after publication.

[Žižek’s example and our adaptation](docs/virtual.zh.md) · [Three scenes](experiments/virtual/Adaptation.lean#L59) · [The fourth scene](experiments/virtual/Publication.lean#L145)

</details>

## Which inferences survive?

We take a passage, build competing readings and make their assumptions explicit in Lean 4. **Each verdict concerns a particular inference.** After checking the proof, we go back to the passage. What licenses the translation?

| Claim | Verdict | Deciding test |
|---|---|---|
| [There are exactly four discourse grids.](cases/a04-four-discourses/README.md) | ✓ Conditional | Fix the slots and cyclic order. [A four-step return alone is too weak.](cases/a04-four-discourses/interpretations/fixed-grid/Model.lean#L77) |
| [A cycle guarantees perpetual motion.](cases/capitalist-discourse/COMPARE.md) | ✗ Counterexample | Spend a counter per move. Step four brings you home [with nothing left for step five](cases/capitalist-discourse/interpretations/depleting-loop/Results.lean.inc#L26). |
| [Two rows prove both signifiers are indispensable.](cases/a07-signifier-represents/SOURCE.md) | ≈ Underdetermined | “Seven, report.” “Seven, absent.” [The second sign alone suffices.](experiments/cross-case/BlindSpots.lean#L14) |
| [An open future keeps every past opportunity alive.](docs/dire-dit.zh.md) | ✗ Counterexample | [Branches that never merge](experiments/dire-dit/Reentry.lean#L68) can still grow forever. |
| [The prisoners must act in haste to know their colours.](cases/d01-logical-time/README.md) | ? Open | [Who saw whom hesitate](cases/d01-logical-time/interpretations/suspensions/Model.lean#L90) can settle the evidence. The urgency remains unexplained. |

**[Explore all 25 cases and the cross-case results in the verdict map →](docs/verdicts.en.md)**

## How does a question travel between models?

```mermaid
flowchart TD
  A["Each gloss has a use of its own"] --> B["A gap on every page"]
  B --x C["One permanent gap"]
  A --> D["Count the reading as an event"]
  D --> E["A reply can distinguish two reports"]
  E -.-> F["Can acting produce evidence for a judgment?"]
```

Solid arrows have constructions or proofs. Crosses mark failed inferences. Dotted arrows are open questions. [Follow four paths through the proofs →](docs/connections.en.md)

## Where we changed our minds

- **Right count, wrong identity.** Two filters agree on five diagrams. Change the starting grid. There are still five, but [the fifth one changes](experiments/cross-case/Discourse.lean#L55).
- **Pairwise waiting can lock a group of three.** A waits for B, B for C, C for A. Require either survivor to be free to move first after any cut, and [both previous solutions disappear](experiments/cross-case/Freedom.lean#L21).
- **Do two pauses establish logical time?** If everyone pauses publicly and in unison, [two models rule out exactly the same colour assignments](cases/d01-logical-time/interpretations/suspensions/Model.lean#L208). Their final answers cannot distinguish them.

[First collection review](docs/first-series.zh.md) · [Case and source index](cases/README.md) · [Experiments and proofs](experiments/README.md) · Most detailed notes are in Chinese.

## Run the checks

Use Python 3.9+ and the [pinned Lean 4 release](lean-toolchain). No Mathlib dependency. From the repository root run both commands.

```sh
python3 scripts/verify.py
python3 experiments/check.py
```

[Lean CI](.github/workflows/ci.yml) checks cases first and then compiles all cross-case experiments. [Reproduction guide and historical records](docs/verification/README.md)
