# LacanIR

[简体中文](README.md) · **English**　　[Case index](cases/README.md) · [Experiments](experiments/README.md) · [Research notes in Chinese](docs/first-series.zh.md) · [Reproduce the proofs](docs/verification/README.md)

> We do not aim to prove Jacques Lacan right. We aim to make Lacan formally disputable in Lean 4.

## Is there a fifth step?

In Milan, Lacan drew a diagram of capitalist discourse. Start at the barred subject and follow the arrows. Four steps bring you back to where you started.

```text
$  →  S₁  →  S₂  →  a  →  $
```

Give two readers the diagram and four counters each. The first keeps every counter. The second gives up one at each step.

| Reader | Start | After four steps | A fifth step? |
|---|---|---|---|
| Keeps the counters | `$` with 4 | `$` with 4 | Yes |
| Spends a counter per step | `$` with 4 | `$` with 0 | No |

Hide the counters and the two readers trace exactly the same arrows. Something stranger follows. **Ask the second reader for a walk of any finite length and you can give them enough counters to do it. Give them any finite supply and they will eventually stop.**

We added the counters. Lacan spoke of a discourse that runs too fast and consumes itself. Lean establishes how little the visible cycle alone settles about its continuation. Whether the counters belong in a reading of Lacan is open to dispute.

[Read the Milan passage and diagram](cases/capitalist-discourse/COMPARE.md) · [Compare the rules](cases/capitalist-discourse/README.md) · [Check the exhaustion proof](cases/capitalist-discourse/interpretations/depleting-loop/Results.lean.inc) · [Compare the models in Lean](cases/capitalist-discourse/comparison/Separation.lean.inc)

## How do we know we are still talking about Lacan?

We want to find out what follows from Lacan’s ideas, including consequences he may never have anticipated. Each case has to survive a question in both directions.

From the text to the proof, **what in the passage licenses this definition?** From the proof back to the text, **when we translate the theorem into words, are we still answering the original question?**

Rival readings of one passage can live side by side. Each case keeps the source, the assumptions a reading adds, the proofs, and the objections together. A counterexample may cost us a reading. It may also reveal that we changed the question.

| Start with a question | Where the dispute lies |
|---|---|
| [How can there be no exception and still a *not-all*?](cases/not-all/README.md) | A change in the semantics of negation lets the two formulas coexist. [How could an exception constitute a whole?](cases/a02-masculine-exception/README.md) |
| [Why exactly four discourses?](cases/a04-four-discourses/README.md) | Fix the positions and cyclic order and four arrangements follow. Test only for a return after four turns and standing still passes too. |
| [Can an ending change the words we have already read?](cases/b02-retroactive-punctuation/RERUN.md) | In a small Chinese grammar, the ending settles whether 在 marks a location or an ongoing action. Did the reader have to retract an earlier judgment? |
| [Cut one ring. Are the other two free?](cases/c06-borromean/RERUN-REVIEW.md) | The model asks whether some order of removal works. Does that capture what Lacan meant by *free*? |

[Browse all cases by theme →](cases/README.md) The first collection contains three pilot studies and 21 further cases. Eight include a second attempt and its independent review. The index is bilingual. Most case notes are in Chinese, with links to French sources and Lean code.

## Run the checks

Use Python 3.9+ and the Lean 4 release specified in [lean-toolchain](lean-toolchain). No Mathlib dependency. Run these commands from the repository root.

```sh
python3 scripts/verify.py
python3 scripts/verify.py --case capitalist-discourse
```

The first command checks every case. The second checks the opening example. [GitHub Actions](.github/workflows/ci.yml) runs the same verifier. The [reproduction guide](docs/verification/README.md) covers compiler selection, the reconstruction of pilot sources, and the distinction between archived reports and a fresh run.
