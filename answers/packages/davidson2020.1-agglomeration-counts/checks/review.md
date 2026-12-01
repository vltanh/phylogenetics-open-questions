# Verification record

Initial source review: 29 November 2026.

- Original Definition 3.1 and Problem 3.5 checked in the full Davidson--Martin del Campo article. Count refers to assignments on fixed vertices, all infinity choices included; no automorphism quotient.
- Hook formula and rerooting attribution checked against Shah--Zaman's primary publication record. Their method is credited as classical, outside the new Lean targets.
- Mathematical proofs checked directly: local larger-neighbour condition is equivalent to the unique-root path condition; legal removal classes partition by the first vertex; deleting a leaf preserves a nonempty induced tree; degree excess identifies two leaves with paths; induction proves the lower bound and both directions of equality.
- Key Mathlib source signatures inspected at the pinned revision: `Walk.cons_isPath_iff`, `Walk.IsPath.concat`, `IsAcyclic.eq_penultimate_of_adj_end`, `Connected.induce_compl_singleton_of_degree_eq_one`, `Iso.isTree_iff`, `IsTree.card_edgeFinset`, `sum_degrees_eq_twice_card_edges`, `card_neighborSet_eq_degree`, `List.Pairwise`, `List.toFinset_card_of_nodup`, `Finset.card_biUnion`, `Finset.card_le_one`, and finite-set sum/cardinality lemmas.
- `checks/static_check.py --schema .../v0.4.schema.json` passed: 17 target signatures match library/Challenge/Solution; shared definitions are identical; implementation and Solution have no admission tokens/new axiom declarations; dependency pin and v0.4 metadata are valid.
- `checks/verify.py` passed: all 987 unlabelled trees of size at most 12 against an independent subset count; individual root counts against all permutations for 25 trees of size at most 7; lower bound, equality class, stronger leaf factor, and evenness checked.
- CLI examples returned 8 orders for the four-vertex path and 12 for the four-vertex star, with root-count vectors `[1,3,3,1]` and `[6,2,2,2]` respectively.
- An independent research agent checked the original source definition, mathematical bridge, lower-bound equality proof, singleton cases, and the principal Mathlib path/induced-tree/degree APIs. No substantive issue was found. Explicit sum-notation scopes were added conservatively after that review.
- Paper PDF generated, all six pages rendered, and layout inspected. No clipped equations, missing references, or overflowing text observed.
- Reproducible `submission.zip` generated from the complete directory, excluding caches and transient TeX outputs.

A subsequent primary-source review identified Gao and Peng’s edge-shelling
formula, degree-factorial bound, and path count as direct antecedents. Their
paper appeared online on 9 August 2020. Davidson and Martín del Campo
published the question on 27 October 2020. The two-to-one edge-shelling
correspondence is given in the manuscript. [Gao and Peng](https://doi.org/10.1007/s10801-020-00965-0)

The pinned build passed all 17 targets. Sandboxed Comparator accepted the
independent exports under the shipped configuration with Lean and NanoDa.
The enforcing dependency audit checked 158 library and Solution declarations.
The arithmetic checker reproduced all 987 tree results and all 25 root-count
permutation checks. The updated PDF was rebuilt with Tectonic and rendered
with Poppler.
