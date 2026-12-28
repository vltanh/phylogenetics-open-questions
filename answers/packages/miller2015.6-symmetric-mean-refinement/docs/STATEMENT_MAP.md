# Exact statement map

All names below have namespace `SymmetricMean` in the implementation and `SymmetricMeanChallenge` in the independent Challenge/Solution.

| Paper | Exported target(s) | Definitions / boundary |
| --- | --- | --- |
| Lemma 1, transitivity and overlap | `auto_transitive`; `orbit_eq_of_overlap` | Literal recursive leaf permutations; finite equal-cardinality compatibility |
| Lemma 2, two-child obstruction | `full_of_two_rows` | Independent local suffix permutations and root swaps |
| Theorem 3, exact orbit classification | `orbit_clade_iff_cylinder` | All finite arity lists; nonempty subset; recursive source cylinders |
| Corollary 4, invariant hierarchies | `invariant_hierarchy_refines`; `source_hierarchy_invariant` | Actual compatible finite clade family |
| Theorem 5, complete fixed-tree description | `fixed_tree_iff_levels`; `level_transitive` | Weighted clade tree; literal relabeling; support and depth lengths |
| Theorem 6, invariant risk | `invariant_risk_classification` | Unique global minimizer and exact objective invariance are explicit hypotheses |
| Corollary 7, finite samples | `finite_mean_classification` | Explicit sample-index permutation, weight preservation, distance isometry, and unique minimizer |
| Corollary 8, population means | `population_mean_classification` | Explicit measure, measurable embedding, measure preservation, distance isometry, and unique minimizer |
| Theorem 9, approximate symmetry | `approximate_symmetry_bound` | Explicit uniform coordinate defect δ≥0; conclusion bounds every forbidden coordinate |
| Crossing-certificate existence | `forbidden_clade_witness` | Contrapositive of the all-height classification |

## Interfaces, not additional hidden theorems

The manuscript uses classical BHV/CAT(0) geometry to instantiate distance-isometry and uniqueness hypotheses. The metric is not implemented in this project. Its ordinary orthant formula explains the `h−1` level-parameter reduction; no machine-cost bound for risk evaluation is claimed.

The standard MSC construction and matched-demographic generator-equivariance argument supply measure preservation. The Lean bridge proves the integral-risk implication, not construction or uniqueness of the underlying stochastic process. The law must have a finite second moment for the BHV application. Complete numerical specifications of demographic functions are unnecessary because the exact symmetry assumptions are stated explicitly.

The Lean classification permits degenerate arities 0 or 1 as well; this only strengthens the finite combinatorial statement. The paper uses branching factors at least two to represent phylogenetic trees without unary vertices. Root and singleton coordinates are permitted in `CladeTree`; the internal topology conclusion is their restriction to proper nonsingleton clades.
