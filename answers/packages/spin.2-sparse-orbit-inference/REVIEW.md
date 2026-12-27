# Review and verification record

**Source-reviewed, uncompiled draft.** No compilation, kernel verification,
transitive axiom audit, Comparator/NanoDa execution, human expert review, or
external Palomar submission is asserted.

## Completed

- Research agent derived and checked the finite transition, wealth, and
  first-crossing recursions, closed factorial updates and total-variation
  obstruction. The coordinating agent independently reviewed the mathematical
  structure and executable.
- Source review checked the pinned Mathlib signatures for finite sum/product
  update, erase identities, absolute products, finite equivalence sums and
  cancellation. It corrected sdiff/erase normalization and a premature cast
  normalization in the factorial update proof. This is not an elaboration run.
- A second research agent independently reviewed every numbered paper result
  against the proof source, including the adaptive finite law and all-order
  total-variation obstruction. The rank statement was restricted to nonnegative
  integers, matching Lean, and the marginal induction now explicitly reverts
  its dependent assumptions before induction.
- All 31 Challenge/Solution/library statement headers and copied definition
  blocks match mechanically. The proof library and Solution contain no source
  admissions or custom axioms; Challenge has intentional placeholders.
- `checks/verify.py` passes 24,039 exact assertions, with only diagnostic
  logarithms outside rational/integer arithmetic.
- `checks/independent_ssm.py`, supplied by the coordinating agent, passes 5,460
  additional exhaustive finite path checks. It confirms the exact six-step
  probability `55/256` of first reaching threshold 2 under its null example.
- `formalization.yaml` validates against the official v0.4 schema fetched by
  the coordinating agent. Metadata describes the uncompiled status and formal
  boundaries explicitly.
- All eight pages of the expanded selector PDF were rendered and visually
  inspected. The final LaTeX build has no warnings or overfull boxes.
- Submission ZIP bytes and SHA-256 payload manifest are rebuilt deterministically
  and checked by `checks/build_submission.py --check`.

## Review corrections affecting interpretation

The finite sequential law may have history-dependent orbit masses; conditional
Monte Carlo sampling assumes iid sites. Those assumptions are stated separately.
Orbit symmetry is a linear constraint, not a certificate of stochastic mixture
membership. General randomization/Dirichlet/group-invariance theory is credited
to prior authors. The singleton blindness theorem concerns this procedure; the
stronger universal collision lower bound was parked rather than asserted.

## Selector continuation

The second stage adds a complete finite iid-law derivation of the calibrated
smallest-symmetry selector: exact multinomial second moments, simultaneous pair
control, a subset-union majority bound, median accuracy, finite first-accepted
selection, integer threshold equivalence, explicit squared-gap power, and
universal finite-alphabet consistency. The statistical mechanism is credited
median-of-means theory. Original SPIn already used observed-pattern sparsity;
that prior contribution is now explicit throughout the package.

`checks/selector_verify.py` passes 16,118 exact assertions, including actual finite
product laws, exact binomial tails, majority laws, median rank conditions, dense
versus sparse implementations, and each hierarchy level on 64-taxon examples.
This is algorithmic/mathematical checking, not a biological benchmark. The source
review checked `Fintype.prod_sum`, finite subset/cardinality bounds, finite minima,
binomial middle bounds and Archimedean power decay against the pinned Mathlib
source. Compilation has not been run.

## Independent selector review

A separate research agent reviewed every statement and proof in `Moments`,
`Amplification`, `Selector` and `Consistency`, together with `SelectorDefs`,
the paper and `src/spin_selector.py`. No mathematical or scope mismatch was
found. The review checked the following points explicitly:

- The probability law is the actual finite iid product law, including zero
  probability atoms. The exact second moment gives a single event controlling
  every pair simultaneously, with failure at most `1/16` when `m*epsilon^2 >= 32`.
- The majority bound follows from actual independent block events, without an
  assumed concentration result. Odd block medians are medians of differences.
- The first-accepted selector controls overcomplex selection without a gap;
  exact selection requires a distinguishing pair for each earlier class.
  The strict squared-gap requirement is `m*Delta^2 > 128`.
- The consistency quantifiers fix the finite alphabet and distribution, then
  give cutoffs valid for every larger block size and block count. No uniform
  lower bound on phylogenetic gaps as the taxon count grows is assumed.
- The implemented JC/K80/K81/SSM groups are nested in the stated order. Sparse
  omission is exact: an orbit present in at most half the blocks has zero
  pair medians. The code's integer threshold agrees with the calibrated rule.
- The target is the smallest linear symmetry class, as defined in the paper.
  Convex stochastic-mixture membership and the original AICc ranking are not
  conclusions of the theorem.

Pinned source signatures were checked for `Fintype.prod_sum`, finite indicator
products, sums, subset-cardinality extraction, `min'_le`, odd binomial middle
bounds, square order equivalences and Archimedean power decay. The independent
review reran all 16,118 exact selector assertions and the 31-target source
synchronization check successfully. No Lean command was run.

## Catalogue status assessment

The independent reviewer checked the literal `spin.2` row: extending SPIn to
larger species counts through sampling-based statistical inference. The arbitrary-
taxon executable, finite iid calibration, finite power and consistent smallest-
symmetry selection address that request in SPIn's original linear-model setting.
The coordinating agent agreed to mark this **Claimed theoretical resolution**.
Growing-taxon uniform power, convex stochastic-mixture membership and preservation
of AICc rankings are not additional requirements of that catalogue row. Practical
benchmarks, specialist priority review and formal validation remain outstanding.

## Open verification work

Elaborate and compile all Lean sources, execute the dependency audit and strict
Comparator/NanoDa checks, and obtain independent specialist review. Python is
not formally refined to Lean. Group-to-model interpretation and the classical
iid exchangeability wrapper are explicitly credited background; the source
targets cover their finite rank ingredient and actual finite observation law.
The standard multiple-prefix union-bound scheduling wrapper is also external
background; the per-length selector risk and finite consistency cutoffs are
explicit targets. Human specialist review of the selector proof drafts remains outstanding.
