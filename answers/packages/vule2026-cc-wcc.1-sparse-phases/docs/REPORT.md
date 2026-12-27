# Proof map

The [draft](paper.pdf) separates recovery of a supplied pure coarsening
from testing a fixed cluster with unknown edge probability. The latter
controls the probability of an unnecessary split under a homogeneous
null model. Neither treats general selection on the test edges.

## Cuts and tie choices

[Basic](../lean/ClusterCuts/Basic.lean) proves schedule independence at
a fixed threshold for nonnegative weights, including asymmetric weights
with oriented cuts. [QuotientGeneral](../lean/ClusterCuts/QuotientGeneral.lean)
projects and lifts recursive runs for disjoint nonempty blocks of
unequal sizes. [QuotientTie](../lean/ClusterCuts/QuotientTie.lean) exhibits
distinct legal outputs on a star at the decimal threshold. In Section 5
`ari_change` gives the exact change in Adjusted Rand Index and
`ari_refinement` gives the strict improvement condition.

## Internal edge connectivity

[ER](../lean/ClusterCuts/ER.lean) proves Theorem 2 with bounded cutoff
errors and the log-log window off its boundary.
[Degree](../lean/ClusterCuts/Degree.lean) and
[Window](../lean/ClusterCuts/Window.lean) bound the lower tail for a single
degree. [Internal](../lean/ClusterCuts/Internal.lean) counts crossing pairs
with one orientation per edge. [Interior](../lean/ClusterCuts/Interior.lean)
bounds the probability of internal cuts in a larger experiment with
unrelated edges outside the block.

At the rounded boundary, [Sharp](../lean/ClusterCuts/Sharp.lean)
uses Stirling's limit and [TailRatio](../lean/ClusterCuts/TailRatio.lean)
uses the adjacent-mass recurrence to determine the leading constant.
[Decouple](../lean/ClusterCuts/Decouple.lean) bounds the effect of
replacing shared edge draws by independent endpoint draws.
[Rounded](../lean/ClusterCuts/Rounded.lean) handles the probability of no
deficient vertices. [Boundary](../lean/ClusterCuts/Boundary.lean)
combines these results in `er_rounded_boundary`. The formula allows
the integer rounding term to oscillate.

## Community recovery

[SBM](../lean/ClusterCuts/SBM.lean) proves the strict quotient limit
for the existence of a successful run. [Recovery](../lean/ClusterCuts/Recovery.lean)
proves the same limit for each deterministic legal selector, failure with
a weak block and the CC result with internal coefficients above one.
CC uses a zero cut threshold. [CC](../lean/ClusterCuts/CC.lean) relates
the zero-cut condition to graph connectivity and proves the single-block
limits on either side of one.

[Pair](../lean/ClusterCuts/Pair.lean) treats the critical interblock cut,
including arbitrary legal tie choices. The shifted square-root window,
joint Gaussian comparison for overlapping critical cuts and the
symmetric triangle calculation in Section 4 are manuscript arguments.
The [finite checker](../checks/verify.py) tests the triangle sign
calculation, tail constant, cut orders and partition comparisons.

## The conditional test

[CalibrationDefs](../lean/ClusterCuts/CalibrationDefs.lean) defines the
search score, conditional rank and procedure. [Calibration](../lean/ClusterCuts/Calibration.lean)
proves the uniform rank bound with ties, the homogeneous fixed-count
law and the false-split guarantee. The theorem concerns the choice of
procedure at the initial cluster. It does not give a power guarantee.
[decisions.py](../checks/decisions.py) checks exact conditional decisions
using component counts and enumerates small null strata.

## Verification

[Challenge](../lean/palomar/ClusterCuts/Challenge.lean) gives the proof
obligations. [Solution](../lean/palomar/ClusterCuts/Solution.lean) uses
the library proofs. The [audit](../lean/scripts/Audit.lean) checks
transitive axiom dependencies. The [comparison script](../checks/comparator.py)
runs Lean, NanoDa and verified con-ron on fresh local exports.
