# Paper–Lean correspondence

The universe is `Fin c`; ordered slots are `Fin r`. Families and costs are
explicit finite-set functions. All costs are natural numbers and the cap `N`
is arbitrary. No optimization-correctness hypothesis is present.

| Paper | Exact declaration | Scope and proof route |
|---|---|---|
| Lemma 1, degree rigidity | `MinRSIE.degree_rigidity` | Coverage, `q <= N`; incidence counting forces total size `c`, then forces cost `q`. |
| Theorem 2, cover identity | `MinRSIE.signedPolynomial_eq_covers` | Actual `Polynomial Int`; finite product expansion and proved inclusion–exclusion. |
| Theorem 3, coefficient cardinality | `MinRSIE.coefficient_eq_count` | Coefficient equals the cardinality of allowed exact-cover tuples of the requested cost. |
| Theorem 3, positivity | `MinRSIE.coefficient_pos_iff` | Positive cardinality iff a witness exists. |
| Corollary 4, feasible cost sets | `MinRSIE.algebraicCosts_eq_feasibleCosts` | Equality of the complete finite sets of costs up to `N`; equal minima follow from this equality. |
| Proposition 5, witness decisions | `MinRSIE.witness_split_iff` | A slot/atom membership restriction retains one feasible branch; arbitrary slot families. |
| Theorem 6(1), component count | `MinRSIE.component_card_bound` | Arbitrary pairwise disjoint finite subsets of size at least two; union-cardinality proof. |
| Theorem 6(2), exact work bound | `MinRSIE.componentWork_bound` | `sum_{S subset U} 2^c(S) <= (1+sqrt 2)^card(U)` under `2*c(S) <= card(S)`. |
| Proper full-child boundary | `MinRSIE.permittedBlocks_full_iff` | A nonempty full component block is allowed exactly when its taxon union is proper in the parent. |

The Challenge imports only Mathlib. Its shared definitions are copied byte for
byte from `Defs.lean` under the same names. Solution imports the proof library
and repeats each Challenge signature verbatim in `MinRSIEChallenge`. The
source checker enforces these correspondences.

## Explicit boundary

The tree/component equivalence and singleton-at-root normalization are cited
background from Semple (2003) and Jansson–Rajaby–Sung (2018). They are not
postulated as Lean axioms, and no raw tree library is imported. The new
optimization step is proved for the equivalent finite component-partition
objects. The paper explains how to interpret the calculation as the MinRS
algorithm through that published characterization.

The polynomial-time factors in implementation cost are derived in the paper;
Lean proves the exact finite exponential sum, not a semantics of the Python
interpreter, zeta-transform memory layout, or integer multiplication. The
reference program is independently checked against raw rooted trees.

## Verification status

The pinned build and sandboxed Comparator with NanoDa verified all nine original
targets. The source and Solution axiom audits found only `propext`,
`Classical.choice`, and `Quot.sound`. The archived PR matches all 29 changed
files of its Git head byte for byte.
