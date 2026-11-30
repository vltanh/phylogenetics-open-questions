# Paper–Lean declaration map

All target declarations have independently copied theorem-free definitions and identical Challenge/Solution headers. All proof files are source-reviewed drafts, uncompiled.

| Paper statement | Library declaration | Palomar target |
|---|---|---|
| Section 2: a complete sorted edge order exists | `FastTree.sorted_exists` | `FastTreeChallenge.sorted_exists` |
| Lemma 1: the unique unordered edge added at a rank | `FastTree.step_succ` | `FastTreeChallenge.step_succ` |
| Lemma 1: actual singleton initialization | `FastTree.output_singletons` | `FastTreeChallenge.output_singletons` |
| Lemma 1: nonempty rooted output hierarchy | `FastTree.output_isTree` | `FastTreeChallenge.output_isTree` |
| Lemma 1: exact prefix-connectivity display criterion | `FastTree.output_displays_iff` | `FastTreeChallenge.output_displays_iff` |
| Theorem 3: anchor-main pair score | `FastTree.anchor_weight` | `FastTreeChallenge.anchor_weight` |
| Theorem 3: main-main pair score | `FastTree.main_weight` | `FastTreeChallenge.main_weight` |
| Theorem 3: main-witness pair score | `FastTree.main_witness_weight` | `FastTreeChallenge.main_witness_weight` |
| Theorem 3: anchor-witness pair score | `FastTree.anchor_witness_weight` | `FastTreeChallenge.anchor_witness_weight` |
| Theorem 3: witness-witness pair score | `FastTree.witnesses_weight` | `FastTreeChallenge.witnesses_weight` |
| Section 4: unordered input-pair symmetry | `FastTree.input_symm` | `FastTreeChallenge.input_symm` |
| Section 4: all requests have three distinct leaves | `FastTree.input_distinct` | `FastTreeChallenge.input_distinct` |
| Theorem 3: no unused declared taxa | `FastTree.leaf_union` | `FastTreeChallenge.leaf_union` |
| Theorem 3: exactly 3n+1 taxa | `FastTree.taxon_count` | `FastTreeChallenge.taxon_count` |
| Theorem 3: explicit binary caterpillar leaf order | `FastTree.goodLevel_injective` | `FastTreeChallenge.goodLevel_injective` |
| Theorem 3: compatibility of every input triplet | `FastTree.input_compatible` | `FastTreeChallenge.input_compatible` |
| Theorem 3: every run rejects every bulk request | `FastTree.bulk_rejected` | `FastTreeChallenge.bulk_rejected` |
| Theorem 3: every run displays every booster | `FastTree.booster_displayed` | `FastTreeChallenge.booster_displayed` |
| Theorem 3: actual bulk enumeration cardinality | `FastTree.count_bulk` | `FastTreeChallenge.count_bulk` |
| Theorem 3: actual booster enumeration cardinality | `FastTree.count_boosters` | `FastTreeChallenge.count_boosters` |
| Theorem 3: exact quadratic booster count | `FastTree.booster_twice` | `FastTreeChallenge.booster_twice` |
| Theorem 3: exact cubic bulk count | `FastTree.bulk_six` | `FastTreeChallenge.bulk_six` |
| Theorem 3: exact every-run score | `FastTree.fasttree_score` | `FastTreeChallenge.fasttree_score` |
| Theorem 3: explicit optimum against every output hierarchy | `FastTree.compatible_optimum` | `FastTreeChallenge.compatible_optimum` |
| Theorem 3: exact retained-fraction formula | `FastTree.retained_fraction` | `FastTreeChallenge.retained_fraction` |
| Corollary 4: all-runs counterexamples to every constant factor | `FastTree.unbounded_approximation` | `FastTreeChallenge.unbounded_approximation` |
| Theorem 2: a least containing cluster is constructed | `FastTree.least_cluster` | `FastTreeChallenge.least_cluster` |
| Theorem 2: refined score N+2−2|LCA| | `FastTree.reflective_lca_weight` | `FastTreeChallenge.reflective_lca_weight` |
| Theorem 2: every crossing pair has strictly lower score | `FastTree.reflective_crossing_lower` | `FastTreeChallenge.reflective_crossing_lower` |
| Theorem 2: every input triplet survives all tie orders | `FastTree.reflective_preserved` | `FastTreeChallenge.reflective_preserved` |
| Theorem 2: exact equality of full reflected triplet relations | `FastTree.reflective_exact` | `FastTreeChallenge.reflective_exact` |
| Theorem 2: nonvacuous existence and exactness of all runs | `FastTree.exact_reflective_runs` | `FastTreeChallenge.exact_reflective_runs` |

The hierarchy/graph representation and mutable union-find implementation correspondence are explained in the manuscript. Prefix edge addition, singleton states, output hierarchy and display equivalence are formalized. General finite-N worst-case approximation remains open.
