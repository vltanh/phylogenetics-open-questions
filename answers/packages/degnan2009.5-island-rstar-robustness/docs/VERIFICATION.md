# Verification record

## Status

Checked 30 November 2026. The build passed with Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The library and Solution axiom audits covered all 23 archived targets and found only `propext`, `Quot.sound`, and `Classical.choice` among their dependencies. The shipped Comparator accepted all targets in both NanoDa and the default Lean kernel.

## Independent mathematical checks

`python checks/verify.py` passes. Its exact checks use rational arithmetic and include:

| Check | Cases |
|---|---:|
| Full labelled-location generator rows, D=2 through 7 | 9,396 |
| Full-location pair contrasts and absorption rewards | 28,188 |
| Finite uniformization laws, including zero migration | 2,808 |
| Finite epoch permutations versus sorted extrema | 28,996 |
| Exact adjacent exchanges | 8,252 |
| Rational initial-occupancy topology laws | 3,780 |
| Pair/triple image overlaps including degenerate endpoints | 72 |
| Randomized-decision lower bounds | 1,326 |

Separately, 136 numerical SciPy matrix-exponential laws agree within `2e-12`. These numerical checks are not formal certificates and are kept separate from the exact counts.

The full-location audit constructs migration events on actual ordered triples of deme locations before projecting to the five transient states; it does not merely repeat the supplied five-state table. The exact uniformization audit multiplies a stochastic matrix and compares the accumulated absorption law after each step with the proposed contrast formula. These checks do not replace the arbitrary-D proof at the explicit-generator level.

## Source consistency

`python lean/scripts/sync_submission.py --check` compares all **23** target theorem headers and copied canonical definitions. The independent Challenge imports Mathlib only. The Solution imports the proof library and supplies a theorem with the same header for each target. The source checker rejects proof admissions and custom axioms in library files. Challenge holes are deliberate.

The Lean files follow the manuscript's proofs: subtraction in the generator, an integrating factor and constant quantity for the ODE, induction and adjacent exchange for epochs, and explicit affine/simplex calculations for the observation laws. The build repairs use the pointwise differentiation lemmas, exact division cancellation, and the pinned list-permutation API. All 23 target statements match the archived PR.

## Formal boundary

The explicit generator and its differential-equation identities are formal definitions and proof targets. The standard CTMC probability-space construction, labelled-location state lumping, and law-of-large-numbers interpretation are cited background. The conditional occupancy class is deliberately free; the paper does not assert that every extremizer is realizable within any independently specified full demographic species-tree model.

## Package checks

The metadata validates against schema v0.4. All seven PDF pages were regenerated, rendered and inspected, including the generator and theorem-map tables. Two TeX builds produced identical PDFs.

The source package script checks every archived member against the current source and records SHA-256 hashes. The archive must be regenerated after any source change.
