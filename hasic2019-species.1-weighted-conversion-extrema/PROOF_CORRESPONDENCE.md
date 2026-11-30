# Exact paper / Lean correspondence

All mathematical definitions are in `lean/WeightedConversion/Defs.lean`. A `History S` is a finite extended binary tree indexed by the actual species tree. Its `project` function prunes lost subtrees and suppresses unary surviving vertices. `Pairing R` is a multiset of species cells dominated by both the duplication and loss occurrence multisets: equivalent to an injective, same-cell partial occurrence pairing. With distinct species leaf labels, different species cells have different descendant subtrees, so no different locations are identified by this representation.

| Paper | Formal declaration(s) | Proof argument |
|---|---|---|
| Theorem 1, universal lower bound | `optimal_lower_bound` | Split `D=m` versus `D>=m+1`; in the second case split `c<=d` versus `d<=c`, then use the exact cost identity. |
| Theorem 1, attainment | `baseline_project`, `baseline_cost`, `reserve_project`, `reserve_cost` | Construct the literal baseline and ancestral-reserve histories; count occurrences and give the conversion multiset. |
| Theorem 1, least attained value | `exact_optimum` | `IsLeast (attainable S d l c) (min (m*d) (d+m*c))`; combines attainment with the bound over every finite history. |
| Lemma 2 | `forced_cherries`, `doubled_duplication_bound` | Structural induction on raw history; a speciation cannot join equal-species observed tips. |
| Lemma 3 | `minimum_duplications_no_losses` | Induct on the species tree; full label coverage forces both daughter projections, and minimum duplication count excludes a duplication at an internal species root. |
| Lemma 4 | `copy_conservation`, `unpaired_duplication` | Literal constructor conservation plus cancellation of paired occurrences on one root-to-taxon path. |
| Corollary 5 | `strict_improvement_iff`, `every_discount_fails`, `uniform_lca_iff` | The exact threshold, a caterpillar witness for every discount, and uniform optimality quantified over all unique binary species trees; covers every nonnegative loss cost. |
| Corollary 6 | `positive_unbounded_gap`, `zero_conversion_optimum` | Substitute positive costs with `m=2k+3,c=1/m`; also the fixed `c=0` case. |

The 13 standalone Challenge/Solution signatures are generated directly from these source statements. Challenge imports only the definitions module. Solution imports the proof library and applies the corresponding theorem. `sync_targets.py --check` verifies exact source equality, not kernel elaboration.

## Boundary

There is no formalized normal-form theorem for arbitrary input gene trees, no assumed normalization oracle, and no formalized runtime or Python-refinement result. The paper's numbered results make none of these claims. The separate general-weight-cone checkpoint is not a theorem of the paper or a Palomar target.

The library and Solution contain no intentional proof holes or custom axioms. This is a source-reviewed **uncompiled** draft: elaboration and kernel acceptance remain untested.
