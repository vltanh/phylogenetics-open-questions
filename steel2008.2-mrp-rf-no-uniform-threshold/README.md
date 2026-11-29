# MRP has no uniform RF consistency threshold

**Question:** `steel2008.2`, from Steel and Rodrigo (2008), *Maximum Likelihood Supertrees*.

**Result:** for every fixed finite inverse temperature β, there are arbitrarily large taxon sets and a generating caterpillar for which one NNI neighbor has strictly smaller expected MRP score under the ordinary, unnormalized Robinson–Foulds exponential error model. Hence no fixed β threshold guarantees consistency uniformly over taxon count. This answers the question negatively for a standard metric explicitly contemplated by the original paper.

**Validation status:** the mathematical argument and Lean source were reviewed, and independent exact computations passed. **Lean has not been compiled.** Kernel checking, axiom audit, Comparator and NanoDa have not been run. This package is a submission-ready **draft**, not a claim of certified Lean compilation or external peer review.

## Main statement

For `n = 4r + 6`, use two rooted caterpillars `A,D`, each with `2r+2` leaves, and two singletons `a,b`. The generating unrooted tree has central resolution `(A,a)|(b,D)`; the alternative has `(A,D)|(a,b)`.

For the full symmetric-difference RF convention, set

\[
q=e^{2\beta},\qquad v=q-1.
\]

A sufficient condition for the alternative to beat the generating tree in expected MRP score is

\[
[96v e^{3v}]^2 < 3n-5.
\]

The left side is fixed at fixed β, so suitable orders exist arbitrarily far out. The bound is intentionally conservative. It does not claim an exact phase boundary or practical tree-size threshold. The broader heterogeneous-parameter and other-metric question `steel2008.1` remains open.

## What drives the proof

1. The complete local Fitch table gives a per-character score difference between −1 and 1. The direct generating polynomial for the two actual NNI trees factors as the square of a caterpillar root-state imbalance.
2. A finite split-size moment converts this polynomial to the exact uniform-input expected score difference. Its positive double-sum formula gives a lower bound `R_(n−2)/64`, where `R_m = 4^m / binom(2m,m)` and `R_m² ≥ 3m+1`.
3. All subsets of common caterpillar splits correspond to positive compositions of the internal path. Their independent binary-refinement counts give the complete RF tilt moment. Its deviation from one is at most `3v exp(3v)/(2n−5)`.
4. Every source tree has `n−3` internal characters, so the adverse effect of the RF tilt is bounded by `(3/2)v exp(3v)`, independently of n. The growing uniform advantage eventually dominates it.

The truth-dependent normalizer is kept throughout. The proof does not assume independent split events or infer exponential-moment convergence from a total-variation approximation.

## Files

- `docs/paper.tex` and `docs/paper.pdf`: full mathematical draft.
- `docs/sources.md`: original-model audit, newer work checked, novelty and interpretation boundaries.
- `lean/MRPRF/Defs.lean`: canonical definitions, including actual labeled trees and Fitch evaluation.
- `lean/MRPRF/Fitch.lean`: local table and exact caterpillar character-polynomial bridge.
- `lean/MRPRF/Moments.lean`: raw split moment, positive closed form and lower bound ingredients.
- `lean/MRPRF/Convolution.lean`: complete composition-count and RF-moment bounds.
- `lean/MRPRF/Main.lean`: finite-size and arbitrary-order certificates.
- `lean/MRPRF/Transfer.lean`: finite weighted-sum transfer to actual Fitch score differences.
- `lean/palomar/MRPRF/`: independent Challenge, matching Solution, comparator configuration and `formalization.yaml`.
- `checks/verify.py`, `checks/verification.json`: independent exact checks and results.
- `checks/source_review.json`: accurate source-review status.

## Theorem map and exact formal scope

| Paper result | Lean declarations |
|---|---|
| Explicit labeled-tree NNI score comparison | `actual_fitch_difference`, `local_difference_bounds` |
| Complete local Fitch polynomial | `joinMass_table`, `nni_character_factor`, `even_nni_character` |
| Lemma 2: direct character moment equals a positive sum | `uniform_gap_moment`, `uniform_gap_closed` |
| Lemma 2: growing uniform advantage | `uniform_gap_lower`, `central_ratio_square` |
| Lemma 3: all RF composition coefficients and moment bound | `compCoeff_le`, `rfMoment_sub_one_le` |
| Theorem 4: quantitative certificate | `finite_size_positive` |
| Theorems 1 and 4: arbitrary orders at every fixed β | `arbitrarily_large_positive`, `every_fixed_beta` |
| Actual-score consequence of exact counting identities | `finite_size_tilted_tree_loss` |

`uniformGap` is defined from the **actual finite Fitch-character polynomial** and raw split-size weights. It is not defined to be the favorable formula. The equality with the positive closed form is proved in the draft.

The formalization uses an explicit finite split/refinement-moment presentation. Standard graph-tree counting bijections identify the split-size weights and composition counts with the uniform tree distribution; these interpretation facts are explained in the paper and are not mechanized graph bijections. The finite transfer theorem exposes the corresponding two exact counting identities. The iid law of large numbers used for the final statistical statement is also outside the Lean development. All new family-specific Fitch identities and finite estimates are supplied without proof placeholders.

## Independent checks

Run from this directory:

```sh
python checks/verify.py
python lean/scripts/check_alignment.py
```

The exact checker passed:

- Complete binary input-tree enumeration for n = 4,5,6,7,8: 3,15,105,945,10395 trees.
- Every nontrivial split-occurrence count and every coefficient of the common-split binomial-moment expansion in those enumerations.
- Direct set-valued Fitch character sums at n = 6,8,10,12,14,18 against the positive rational formula.
- The elementary convolution and central-ratio inequalities through index 100.
- Six-taxon total losses 627 (caterpillar) and 621 (three-cherry tree), correcting the direction named in the original continuity proof without changing that proof's existence conclusion.

The static alignment script passed all **13** Challenge/Solution statement pairs and verified that only canonical definitions are imported by the Challenge. Proof modules and Solution contain no `sorry`, `admit`, custom `axiom`, or `native_decide`. The Challenge intentionally contains 13 holes.

## Submission and later kernel validation

The project pins Lean/Mathlib `v4.37.0-rc1`, matching the reference layout. See `SUBMISSION.md` for the exact entry points. No Lean dependency installation or compilation was performed for this work.

Research and source drafting used GPT-6 Astra Pro through OpenAI Codex. A separate integrating agent reviewed the mathematical argument, the finite-moment normalization, the proof interfaces and the checks. Human scientific review and Lean elaboration remain pending.

## Prepared archive

`submission.zip` contains the complete source package, paper, checks, examples where applicable, and the repository license. `MANIFEST.json` lists file hashes. See `SUBMISSION.md` for the entry points and pending validation steps. The archive has not been submitted externally.
