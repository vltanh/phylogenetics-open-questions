# Weighted reconciliation checkpoint

## Established: Claimed exact all-weight computation

The package now gives a concrete exact frontier recurrence for arbitrary observed binary gene topology and all nonnegative duplication, loss and conversion weights. The root recurrence and the unrestricted original history-cost set have the same attained least value, with an actual finite history and injective same-species pairing witness.

The finite search follows from a proved source-model bound: every competitor has a history of no greater cost with at most `2(n−1)` duplications, anonymous entry cap `2n−1`, and at most `2m(2n−1)−1` history nodes. Marked recipient cancellation, pruning and an explicit hidden-event charging argument establish the bound without an assumed optimization oracle. Zero and irrational weights are included in the mathematical existence statements.

The executable returns exact rational costs, literal histories and actual pairs. A general state records the species cell, the occurrence-labelled native frontier and anonymous lineage count. Concrete decomposition and realization prove the recurrence; the global theorem uses them together with the witness bound. Canonical indexed evaluation uses `O(m n² 2ⁿ)` exact weight arithmetic/comparison operations. The Python reference has additional structural hashing overhead; no implementation refinement or full Python RAM-time theorem is claimed.

The earlier sharp cone is retained: a globally optimal LCA loss extension exists uniformly over all valid inputs **if and only if `c >= d`**. In that cone, the native frontier is fixed, no hidden duplication is needed, cap `n` suffices, and the same lineage recurrence has `O(m n²)` indexed arithmetic complexity. Arbitrary extinct loss extensions remain necessary; the fixed minimum-loss LCA history need not be optimal.

The doubled-leaf family retains its exact unrestricted optimum `min(md,d+mc)` at all weights, with a linear-size optimal output. Every discount `c<d` violates uniform LCA optimality, and approximation gaps are unbounded across positive weight triples.

## What remains open

**General polynomial-time complexity outside the cone.** The all-weight algorithm is exponential in the number of observed genes. It does not settle whether arbitrary-topology weighted reconciliation with `c<d` has a polynomial algorithm, or whether that region is hard. Failure of uniform LCA completion is not itself a hardness proof.

**Smaller frontier representations or parameterized bounds.** The `2ⁿ` count uses every canonical nested occurrence-frontier pair. A useful structural restriction could reduce that state space while retaining all original histories. Restricting the source model to a convenient gene shape would only give a special case.

**Faster cone evaluation.** The proved native-event reduction and the concrete recurrence now close the old recurrence-to-history gap. A future speedup would need a proved property of the anonymous-lineage value functions, such as the right discrete convexity; no such property is assumed here.

**Kernel and external review.** The Lean source has been mathematically reviewed, audited for concrete source/API defects, and synchronized with 50 isolated targets, but has not been compiled. Kernel checking, Comparator/NanoDa, a real axiom report, specialist review, and service submission remain unperformed.

The directory is therefore marked **Claimed for exact all-weight computation**, with the unresolved polynomial/hardness classification stated explicitly. It should not be represented as a polynomial solution for every weight triple.
