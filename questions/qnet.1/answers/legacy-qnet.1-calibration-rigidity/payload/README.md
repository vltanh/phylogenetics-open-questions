# Rigidity of independent calibrations of circular quartet weights

**Question: `qnet.1` (2007). Status: Partial.** The classification below is a
**Claimed** result. The broader problem of deriving better quartet weights from
sequence data remains open. Lean proofs are source-reviewed drafts; they have
not been compiled or kernel checked.

For a fixed circular order on **any number of taxa `n ≥ 5`**, a family of
independent functions `F_q : ℝ≥0 → ℝ≥0`, each fixing zero, preserves every
nonnegative circular quartet-weight profile **if and only if all supported
coordinates use one common linear scale**:

`F_q(x) = c x`, with the same `c ≥ 0` for every supported quartet.

No continuity or measurability is assumed. Functions on quartets forbidden by
the order are constrained only at zero, because those coordinates are always
zero. The result concerns an independent function of each single weight; a
function of all three quartet-topology weights is outside this classification.

The cutoff is sharp. On four taxa, every common zero-fixing function preserves
the fixed-order cone. On five or more taxa, squaring and saturation `x/(1+x)`
fail already on two unit-weight splits. This settles a broad model-preserving
postprocessing question without restricting the number of taxa or splits.

## What this changes

Multiplying individual exact quartet weights by confidence factors retains
the circular-model guarantee for every input only when the factors agree on
all supported rows. Confidence can instead weight residuals in a least-squares
fit. Nonnegative residual weights, positive on the private quartet for each
split, retain a unique exact solution. This is an exact-input guarantee; no
finite-sample accuracy or statistical optimality is claimed.

The proof constructs the circular splits as literal taxon intervals. Each has
an explicit private quartet, and every split reaches the cherry `[1,2]` through
at most two explicit quartet overlaps. These facts force the calibration
functions to agree. A shared quartet for two splits forces additivity, and
nonnegativity forces linearity. The Lean draft proves this combinatorial bridge
rather than assuming it.

## Deliverables

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Definitions](lean/QuartetCalibration/Defs.lean),
  [circular geometry](lean/QuartetCalibration/Geometry.lean), and
  [main proofs](lean/QuartetCalibration/Main.lean).
- [Independent exact checks](checks/verify.py), including the usable
  `certify_profile(n, observations)` membership-certificate routine.
- [Palomar Challenge](lean/palomar/QuartetCalibration/Challenge.lean),
  [Solution](lean/palomar/QuartetCalibration/Solution.lean),
  [Comparator configuration](lean/palomar/QuartetCalibration/comparator.json),
  and [v0.4 metadata](lean/palomar/QuartetCalibration/formalization.yaml).
- [Research and prior-work record](RESEARCH.md) and
  [submission instructions](SUBMISSION.md).

## What was already known

The circular weight model, QNet consistency and private quartet rows are
established in [Grünewald, Moulton and Spillner (2009)](https://doi.org/10.1016/j.dam.2008.06.038).
We claim the independent-calibration classification and uniform overlap proof,
not those earlier results. The weighted-residual observation is an elementary
consequence included to provide a useful alternative.

The neighboring **`qnet.2` supernetwork direction is already answered by
[SuperQ (2013)](https://doi.org/10.1109/TCBB.2013.8)**, following its 2008
conference version. SuperQ breaks partial trees into quartets and adapts QNet
to assemble a supernetwork. No new solution to that question is claimed here.

An earlier repository research screen mentioned both questions and recorded
that no substantial new weighting theorem had been established. The all-ref
audit found no existing package or original calibration result for this route.
See `RESEARCH.md` for the exact distinction and search record. Priority remains
subject to specialist review.

## Verification

The independent checks passed using exact rational arithmetic and a set-based
split census, separate from the Lean interval encoding:

| Check | Count |
| --- | ---: |
| Incidence entries, 4–15 taxa | 901,368 |
| Private quartet witnesses | 442 |
| Explicit overlap paths | 440 |
| Exact and scaled profiles, including four-taxon nonlinear cases | 120 |
| Nonlinear obstruction cases | 22 |
| Binary five-taxon diagonal calibrations, exhaustively classified | 1,024 |
| Exact weighted-loss comparisons | 243 |

Exactly two of the 1,024 binary calibrations preserve all single-split profiles:
the two constant calibrations. The scripts also verify the exact saturation
obstruction: its observed shared-row value is `2/3`, but private rows force `1`.

All **14** Challenge/Solution statement headers match exactly; shared definitions
match byte for byte. Proof modules and Solution contain no admissions, custom
axioms or `native_decide`. The only intentional proof holes are in the Challenge.
The metadata validates against the official formalization v0.4 schema.

```sh
python3 checks/verify.py
python3 lean/scripts/check_interfaces.py
```

These are source and mathematical audits, not Lean kernel verification.
Compilation, runtime axiom inspection, Comparator/NanoDa and human expert
review remain pending. The package is prepared for submission; no external
Palomar submission has been made. Lean and Mathlib are pinned at
`v4.37.0-rc1`, with the exact Mathlib revision in the manifest.

## Remaining work

Develop a statistically justified sequence-to-weight estimator, study finite
noise and missing quartet rows, and determine how confidence-weighted residual
fitting interacts with circular-order selection. Those tasks are not closed by
the classification. The fixed-order proof does not assume or establish a
model for gene-tree estimation error or admixture.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex generated the research, proofs,
Lean draft, checks and manuscript, with independent coordinating-agent review.
No human line-by-line proof review or source-author endorsement is asserted.
Apache-2.0, under the repository's [LICENSE](../../docs/LICENSE).
