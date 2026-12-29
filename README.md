# Subsystems of Random Steiner Triple Systems

**James Kurz** · Independent Researcher · james.kurz@gmail.com · [ORCID 0009-0005-1784-7675](https://orcid.org/0009-0005-1784-7675)

Suppose a club wants its members to meet in groups of three, so that every two members share exactly one group. Such a schedule is called a Steiner triple system. It exists whenever the number of members leaves remainder 1 or 3 on division by 6, and for large clubs there are enormously many. Sometimes a schedule hides a smaller complete one: seven members, say, who form all their shared groups among themselves. How often does that happen in a schedule chosen at random?

In 1980 Robert Quackenbush conjectured that it almost never happens. In 2021 Daniel Heinlein and Patric Östergård predicted something more precise. Hidden schedules on seven points should appear at a small steady rate, once in 168 schedules on average, and larger ones should disappear. This project proves their prediction for hidden schedules of every size at once. As the number of points grows, the share of schedules with nothing hidden inside tends to **99.41%**, and more exactly to e^(−1/168).

There is a second way for a schedule to be free of internal structure. It may have no way of being folded down to a smaller schedule, and mathematicians then call it *simple*. Here the share tends to **100%**, and the exceptions are extraordinarily rare.

[Read the paper (PDF)](paper/paper.pdf) · [Formal statements](lean/StsSubsystemsChallenge.lean) · [Formal proof](lean/StsSubsystems/) · [Zenodo DOI](https://doi.org/10.5281/zenodo.25760930) · [Hexagon](https://hexagonmath.org/abs/2612.11367)

## Main results

Let S be a uniformly random Steiner triple system on n labelled points, and let S_n be the number of all of them. A *subsystem* is a set of points whose triples form a Steiner triple system of their own. We count the proper subsystems with at least seven points. The seven-point ones are called *Fano planes*. A system with no such subsystem is called *planar*. All statements are limits as n grows through the values n ≡ 1, 3 (mod 6).

**Theorem 1.**

1. A subsystem with nine or more points occurs with probability (1/432 + o(1)) / n³.
2. The number of proper subsystems follows a Poisson law with mean 1/168. This is Conjecture 1 of Heinlein and Östergård ([arXiv:2104.06825](https://arxiv.org/abs/2104.06825)).
3. The probability that S is planar tends to e^(−1/168) ≈ 0.9940652994.
4. The number of planar systems is (1 + o(1)) · √(3/2) · e^(65/252) · (n/e²)^(n(n−1)/6) · e^((1/12 + (ln 2)/2) n).
5. All but a proportion O(1/n³) of the systems are simple. Their number is given by the same formula with e^(19/72) in place of e^(65/252).

**Two tools.** The proof adds two short arguments to earlier counting theorems.

- **Theorem 2** bounds the number of ways to split any finite graph into triangles, using only the number of common neighbours of the two ends of each edge. It rules out all large subsystems.
- **Lemma 3** says that every Steiner triple system on w points contains ⌊wr/12⌋ triples that use no point more than r times. It rules out the subsystems of intermediate size.

**Further results.** Section 6 of the paper goes beyond Theorem 1.

- For each fixed j, the number of systems with exactly j proper subsystems is (1 + o(1)) · S_n · e^(−1/168) · (1/168)^j / j!.
- The subsystems are almost always Fano planes with no point in common. The probability that this fails is (1/1152 + o(1)) / n.
- For every fixed size w ≥ 9 we find the exact asymptotic probability that the largest subsystem, or the smallest, has w points.
- The probability that S is not simple is at most exp(−((ln 3)/6 − o(1)) n²). When n = 3m and m ≡ 1, 3 (mod 6), we also find the number of exceptions asymptotically, in terms of S_m and the number of Latin squares of order m.
- The same Poisson law holds for splitting K_n into triangles after a sparse set of edges has been removed.
- The bound in Theorem 2 can be sharpened to a finite sum that is smaller for every edge with at least two common neighbours.

## Machine-checked verification

Lean is a proof assistant: a program that accepts a proof only if every step follows from the rules of logic. You need Python 3, [elan](https://github.com/leanprover/elan), which installs the right version of Lean, and [tectonic](https://tectonic-typesetting.github.io) to rebuild the PDF.

```sh
(cd lean && lake exe cache get)   # first time only: downloads compiled Mathlib
./verify_all.sh
```

The first run also compiles the two companion libraries described below, which takes much longer than later runs. The script does seven things.

1. Checks the constants and small cases of the paper in Python, including those of Section 6.
2. Scans the Lean sources for unfinished proofs and forbidden shortcuts.
3. Builds the Lean 4.37.0 proof, treating warnings as errors.
4. Confirms that the proof uses only Lean's three standard axioms.
5. Confirms that the proved statements match the statement-only file, and that this comparison rejects a file with open proofs.
6. Replays the compiled proof through the Lean kernel with `leanchecker`.
7. Compiles the paper.

| Result in the paper | Lean declaration |
| --- | --- |
| Theorem 1(1) | `order_ge_9_rate` |
| Theorem 1(2), Poisson law | `heinlein_ostergard_poisson` |
| Theorem 1(3) | `quackenbush_exact_limit` |
| Theorem 1(4) | `planar_sts_asymptotic` |
| Theorem 1(5) | `simple_sts_asymptotic` |
| Theorem 2, discrete form | `universal_entropy_bound` |
| Lemma 3 | `greedy_subpacking_extraction` |

All seven are in the namespace `PalomarStsSubsystems`, in [`lean/StsSubsystemsSolution.lean`](lean/StsSubsystemsSolution.lean).

## Repository structure

| Path | Contents |
| --- | --- |
| [`paper/`](paper/) | The manuscript, in LaTeX and PDF |
| [`lean/StsSubsystems/`](lean/StsSubsystems/) | The formal proof, nine modules |
| [`lean/StsSubsystemsChallenge.lean`](lean/StsSubsystemsChallenge.lean) | Definitions and theorem statements over Mathlib only, with the proofs left out |
| [`lean/StsSubsystemsSolution.lean`](lean/StsSubsystemsSolution.lean) | The same statements, each proved from the library |
| [`lean/StsSubsystemsAudit.lean`](lean/StsSubsystemsAudit.lean), [`lean/scripts/`](lean/scripts/) | The axiom check and the comparison script |
| [`lean/formalization.yaml`](lean/formalization.yaml) | Metadata for the formalization |
| [`scripts/verify_quackenbush.py`](scripts/verify_quackenbush.py) | Checks of constants and small cases, standard library only |
| [`verify_all.sh`](verify_all.sh) | Runs everything |

## About

**What is proved where.** Theorem 1, Theorem 2 in its discrete form, and Lemma 3 are formally verified in Lean 4 relative to two pinned libraries by the same author. [`StsV4`](https://github.com/jameskurz-personal/steiner-triple-systems-asymptotics) (commit `61e15263`, [paper](https://doi.org/10.5281/zenodo.25704666)) supplies the asymptotic number of Steiner triple systems and the Poisson law for Fano planes. [`TdHost`](https://github.com/jameskurz-personal/triangle-decompositions-nearly-complete-graphs) (commit `ae41e1fe`, [paper](https://doi.org/10.5281/zenodo.25703383)) supplies the probability that a random system contains a given sparse set of triples. Both are proved in Lean, and this work depends on both. The paper proves Theorem 2 with an integral, and the Lean version uses a finite sum. All of Section 6 is proved in the paper only, not in Lean. The Python script checks its constants and small cases, which is not a proof.

**Limits.** The theorems describe what happens as n tends to infinity. The method says nothing useful about orders that could be handled in practice, since the inputs apply to Fano planes only for n above 6^300.

**Earlier work.** The law for seven-point subsystems, and with it the failure of Quackenbush's conjecture, was already proved in `StsV4`. New here is the exclusion of all larger subsystems and what follows from it. The corresponding results for Latin squares are due to Divoux, Kelly, Kennedy and Sidhu; Gill, Mammoliti and Wanless; Allsop and Wanless; and Kopfová, Kwan, Montgomery and Petrova.

**How it was made.** The argument, the Lean proof and the text were developed with substantial assistance from AI systems, under the direction of James Kurz, who takes full responsibility for the content. Separate AI models reviewed earlier drafts and prompted corrections. The paper has not yet been peer reviewed.

**Licence.** Code is released under the [MIT License](LICENSE). The manuscript is released under [CC BY 4.0](paper/LICENSE.md).
