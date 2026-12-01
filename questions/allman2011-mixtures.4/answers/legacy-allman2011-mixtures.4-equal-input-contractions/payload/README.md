# Equal-input trees and the complete fibre of two contractions

Question [`allman2011-mixtures.4`](https://doi.org/10.1109/TCBB.2010.79) asks whether the containment of an unmixed phylogenetic model in a mixture on two other trees extends beyond Jukes--Cantor.

This draft extends the two-contraction construction of Allman--Rhodes--Sullivant (2012) to **every finite-state equal-input model**, including F81 with arbitrary unequal base frequencies. It also gives the **entire positive local decomposition fibre**, explicitly parametrized by two disjoint open intervals. Common conditional subtrees can be attached without changing the identity, so the result has no fixed taxon-count restriction.

The reference layout is `fischer2025-perfect.3-fixing-taxon-extremum`: [paper](docs/paper.pdf), [TeX source](docs/paper.tex), pinned Lean project, independent exact checks, and a Palomar Challenge/Solution package.

## Result

For a three-edge equal-input star, let `a,b,c` be the edge survival parameters in `(0,1)`. Its five boundary-partition masses are

| Partition | Mass |
| --- | --- |
| `12|3` | `A = ab(1-c)` |
| `13|2` | `B = ac(1-b)` |
| `23|1` | `C = bc(1-a)` |
| `123` | `D = abc` |
| `1|2|3` | `E = 1-ab-ac-bc+2abc` |

They satisfy `ED-A(B+C)=abc(1-a)(1-b)>0`. Every positive mixture

`λ P(1,x,y) + (1-λ) P(z,1,w) = P(a,b,c)`

at the partition level is obtained exactly once by choosing

`u ∈ (0,AB/E) ∪ (D-AC/E,D)`

and setting

`v=D-u`, `α=u(E(D-u)-AC)/(B(D-u)-Cu)`, `β=A-α`,

`λ=(u+α)(u+B)/u`, `x=u/(u+B)`, `y=u/(u+α)`,

`z=v/(v+C)`, `w=v/(v+β)`.

All five mixture parameters lie in `(0,1)`. Choosing `u=AB/(2E)` gives one explicit rational construction. The theorem actually holds for every positive normalized five-mass vector with `ED>A(B+C)`, not only those arising from a single star.

The complete **observable** fibre has the same description whenever the stationary distribution has three positive-probability states, or two positive-probability states with unequal probabilities. This includes all positive finite-state distributions except the uniform binary case and a one-state alphabet. Existence still holds in the uniform binary case, where the partition-to-pattern map is not injective.

Two components are necessary within these specified contraction models when the emission map is injective. Any common finite conditional attachments preserve the equality; these attachments may themselves use other models.

## Scope

The two chosen edges are contracted, so they have **zero length** in the original refined trees. Every retained local edge has positive finite length. This extends the precise boundary mechanism of the prior JC construction; it does not give mimicking with all edges positive on two fully resolved trees.

The original catalogue question is **partially answered**: the phenomenon extends to the entire equal-input/F81 class. General K2P, K3P, GTR, and general-Markov containment classifications remain open here. This is also not a proof of generic nonidentifiability of two-tree mixtures. The full-fibre classification is local; attachments that lose information may create additional decompositions.

The paper credits the 2012 JC theorem and the 2017 equal-input/random-cluster equivalence. [RESEARCH.md](RESEARCH.md) records the question selection, prior-work exclusions, source audit, and remaining questions.

## Paper and Lean correspondence

| Paper | Lean targets |
| --- | --- |
| Lemma 1 | `star_gap`, `star_positive`, `law_injective`, `law_injective_unequal` |
| Theorem 2 | `admissible_intervals`, `split_iff_admissible`, `reconstruction_correct`, `reconstruction_inverse`, `mass_fibre` |
| Theorem 3 | `equal_input_mimicking`, `observable_fibre`, `single_contraction_impossible` |
| Theorem 4 | `attach_mixture` |

The definitions are finite polynomial expressions and finite sums. The random-cluster description is the model definition in both the paper and Lean; equivalence with the usual Markov process is a cited foundational result. No unformalized stochastic-process claim is hidden among the Lean targets.

## Verification status

**Source-reviewed, uncompiled Lean draft.** The library and supplied Solution contain no admitted proofs or new axioms. Compilation, elaboration, kernel checks, executed axiom audits, Comparator, and NanoDa have not been run. Static declaration/definition checks and exact arithmetic tests do not replace those checks.

The independent Python checks passed:

- 162 positive decompositions on 27 star parameter triples;
- 17,334 exact pattern equalities against a separate hidden-root Markov pruning calculation, including alphabets of sizes 2, 3, and 4;
- 678 general five-mass vectors satisfying the gap condition;
- 13,872 interval, endpoint, and pole checks;
- four exact emission-matrix rank checks, including the exceptional uniform binary case.

```sh
python3 checks/verify.py
python3 lean/scripts/check_sources.py
python3 lean/scripts/sync_challenge_defs.py --check
```

For later kernel verification:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/EqualInputContractions/comparator.json
```

Lean is pinned to `v4.37.0-rc1`; Mathlib is pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Palomar package has 13 exact independent Challenge targets, matching Solution statements, comparator configuration, and `formalization.yaml` v0.4 metadata. It is prepared for submission review; no external submission or acceptance is claimed.

The complete submission archive and instructions are in [SUBMISSION.md](SUBMISSION.md); [VERIFICATION.md](VERIFICATION.md) records the independent reviews and final packaging checks.

## Layout

- `docs/paper.tex`, `docs/paper.pdf`: manuscript.
- `lean/EqualInputContractions/Defs.lean`: theorem-free definitions shared verbatim with the Challenge.
- `lean/EqualInputContractions/Laws.lean`: positive star masses, emission independence, attachment linearity.
- `lean/EqualInputContractions/Fibre.lean`: complete scalar fibre and rational reconstruction.
- `lean/EqualInputContractions/Main.lean`: model consequences and exact fibre bijection.
- `lean/palomar/EqualInputContractions/`: Challenge, Solution, Comparator, metadata.
- `lean/scripts/`: source synchronization, declaration checks, and later axiom audit.
- `checks/verify.py`: independent exact arithmetic verification.

## Credits

The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6 Astra Pro), with parallel agents, developed the extension and fibre calculation and wrote the draft paper, Lean source, checks, and package. No original-author endorsement or human peer review is claimed. License: Apache-2.0, following the repository.
