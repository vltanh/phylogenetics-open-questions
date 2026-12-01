# Paper and Lean correspondence

## Exact mathematical objects

`EdgeData n m` is a loopless multigraph with named edge occurrences. Parallel occurrences are allowed, and each has a separate edge label. `Step G a q` is the literal selected-arc relation on a finite directed graph. Its main spines select the first-stage reticulations according to `a`; its edge reticulations select one incident variable spine according to `q`.

The Lean graph retains a unary position at each nonincident index of each variable spine. Its leaf labels and reticulations are the same as in the compact binary graph. `reaches_iff_desc` proves that the closed descendant formulas coincide with reflexive transitive closure of `Step`; no graph interpretation is a hypothesis.

`properClusters` is the family of actual finite leaf sets over all switchings and all vertices, with the full taxon set excluded. `properClusters_eq_image` proves both completeness and realizability of the code families. `encode_injective` resolves all duplicate-counting questions.

## Correspondence

| Paper result | Lean target |
| --- | --- |
| Explicit switched descendants | `reaches_iff_desc`, `cluster_membership_iff_path` |
| Contemporaneous temporal times | `leaf_clock`, `arc_clock` |
| Acyclicity and no shortcuts | `acyclic`, `no_shortcut` |
| Deleting unary spine positions | `collapse_reaches_iff`, `contraction_preserves_cluster_family` |
| Main/local cluster families | `top_cluster_encoded`, `track_cluster_encoded`, `main_code_realized`, `local_code_realized` |
| Distinct coding and exact count | `encode_injective`, `properClusters_eq_image`, `exact_cluster_count` |
| Root-inclusive variant | `root_inclusive_count` |
| Maximum triangle-cut assignments | `triangleScore_eq_top_iff`, `triangle_top_count` |
| Explicit triangle replication | `amplifiedData`, `amplified_cut_card`, `amplified_partition` |
| Top-digit extraction identity | `SoftwiredAmplification.binary_half_top_digit` |
| One-query integer reduction | `cluster_count_recovers_independent_sets` |

## Formal boundary

The principal new graph/counting/reduction statements are supplied as complete Lean proof drafts, without added axioms or admissions. The contraction module proves literal before/after path equivalence and equality of the entire cluster family; it is stronger than merely noting that a unary vertex and its child have the same descendants.

The paper applies that generic theorem successively to all nonincident spine vertices. It gives direct degree accounting and tree-child verification for the resulting compact binary graph. The complete compact graph normalization process is not packaged as a separate typed end-to-end Lean constructor theorem. The Python program constructs that compact graph independently and checks its structure.

Classical #IndependentSet hardness, published polynomial Cluster Containment for tree-child networks, and standard polynomial-bit integer arithmetic are cited external mathematical facts. No axioms encoding these complexity theorems are introduced in Lean. No formal runtime refinement of Python, Turing-machine complexity framework, or proof of unrestricted #P membership is claimed.

## Verification level

The files were mathematically and syntactically reviewed against the pinned Lean/Mathlib source APIs. They were **not compiled or kernel checked**. Source review, even with an independent reviewer, is not a substitute for elaboration and kernel verification. The independent computational checks use actual adjacency lists and switching choices; they are evidence for finite instances, not the uniform proof.
