# Scope, model and proof review

Reviewed 1 December 2026 against the full [Disanto–Rosenberg primary paper](https://rosenberglab.stanford.edu/papers/DisantoRosenberg2019-JMathBiol.pdf),
the original PR #445 head `92fdcced74212d0011edddeb58996629c7e69924`, and
this package's manuscript and Lean sources.

## Literal question and classification

Section 4, printed page 168, says that ordinary histories of the completely
balanced family can be counted recursively but their asymptotic growth is
unknown. Section 6, printed page 185, returns to this gap and separately asks
whether the generating-tree and generating-function approaches for compact
histories extend to ordinary histories. Both components in `question.json`
therefore come from the source. Its Section 2.2 compares growth using roots
and exponential order; it does not require an asymptotic ratio of raw counts
to one particular simple expression.

The manuscript completely determines the growth at that scale, including an
explicit limiting constant and a quantitative normalized-logarithm error.
The finite sandwich is proved for every height and cut, including the empty
internal-node tree. Its analytic consequences are complete mathematical
arguments even though their limit notation is outside the finite Lean targets.
The growth theorem remains a complete **Claimed** result, and its finite proof
artifact is **Verified**.

The combined catalogue question remains **Partial** because the package does
not supply the requested extension of generating-tree and generating-function
methods. Radius zero for the ordinary leaf-count series prevents using its
positive-radius analytic singularities unchanged. It does not disprove formal
generating functions, a different normalization, or a generating-tree encoding.
Consequently this artifact **Advances** the combined question. The reason is a
literal unresolved component, not a demand for sharper raw-count asymptotics,
an unspecified useful normalization, or additional Lean analysis targets.

## Concrete model

The source's ordinary matching history assigns each internal gene-tree event
to an ancestral species edge and preserves inclusive event ancestry. Identifying
an internal species node with the edge immediately above it, including the
root edge, gives exactly `IsHistory`. The definition is a subtype of actual
maps on internal nodes, not a recurrence or a count of compact histories.
Fixed child order only gives a concrete representation of the matching labelled
tree. Distinct fixed leaf labels identify corresponding gene/species clades;
there is no quotient of event assignments by a symmetry group. Changing those
labels or the plane drawing does not change the matching-tree count.

`perfect h` is the source's balanced tree with `2^h` leaves. The one-leaf tree
has one empty history. Internal-node cardinality, the relation between nodes
and leaves, ancestor depth, and the unique edge at a specified admissible depth
are proved. Equal depths identify edges only on the same event's ancestor path,
which avoids collapsing unrelated branches.

## Proof review

The lower construction chooses an independent bounded heap in each bottom
core and sends upper events to the root edge. A heap label gives a depth on
that core's common ancestral path. The depth bound, monotonicity, history axioms,
label recovery and forest-product cardinality are proved; no existence of a
suitable map is assumed. Zero cut and zero core height are included.

The upper construction labels every actual image edge by reverse depth. This
is an injective encoding into heaps because the ancestor path and depth recover
the edge. Discarding inequalities across a cut gives an upper bound, not an
unproved surjectivity assertion. Hook inequalities follow by induction from
the finite power-sum bounds and exact heap-cardinality recurrence. Multiplication
and powers give the original sandwich without cancellation in natural numbers.

The paper derives the hook logarithm as an explicit finite sum, bounds its tail
by `(t+2) log(2) / 2^t`, and chooses `t=floor(log2 h)`. The lower and upper
logarithms differ from `log h - kappa` by at most `4(t+1)/h` for `h>=4`.
Exponentiation gives the stated root limit; changing from height to leaf count
gives the stated error. The nonzero coefficient roots of the leaf-count series
are unbounded, so its radius is zero. These deductions use the proved finite
inequalities and elementary analysis; numerical fits do not establish them.

The published extended-history recursion is credited background and is used
only in the numerical evaluator. Direct edge-map enumeration independently
checks the small values. Generic tree, history and heap foundations reused
from repository PR #319 are attributed; its extremum over all matching trees
is a different question from this fixed balanced family. No duplicate complete
balanced growth theorem was found in the reviewed primary-source search.
Publication priority remains a limited research assessment.

## Preservation and verification

All 46 original public library theorem headers and all 13 original submission
targets are preserved. Earlier integration repairs changed elaboration details:
the same finite history subtype now synthesizes its Fintype directly, dependent
tree injections have explicit types, and cardinality/induction/simplification
proof steps use the pinned APIs. The history conditions, tree, heap, depth,
ancestor, hook and patch constructions have their original mathematical meaning.
This review changes no mathematical proof source. It extends the audit script
to inspect all 306 library/Solution declarations instead of selected targets
alone. Current source hashes and the original headers are retained in
`checks/target-fidelity.json`.

Fresh pinned build and 13 target axiom audits pass. The enforcing whole-library
audit permits only `propext`, `Classical.choice`, and `Quot.sound`. Comparator
accepts all 13 targets under both NanoDa and Lean's default kernel in one
invocation. The exact checker reproduces all original integer checks and the
separately labelled floating illustrations. The static package checker validates
target equality, admission boundaries, pins, metadata and every archive member.
These are agent reviews and machine checks, not source-author endorsement or
external registry acceptance.
