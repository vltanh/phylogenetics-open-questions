# Independent source, algorithm and cost review

**Reviewer:** separate GPT-6 Astra Pro coordinating-team agent, 29 November 2026.

**Status:** bounded mathematical and source/API review. **No Lean compilation, kernel verification, runtime axiom audit or Palomar comparator run was performed.** This is not human peer review or a novelty determination.

## Mathematical checks

- Reviewed `Defs.lean`, `Insertion.lean`, `Local.lean`, `Adaptive.lean` and `Hierarchy.lean` against their stated assumptions.
- The concrete insertion theorem is mathematically correct for canonical ordered binary trees when the newly inserted taxon is the largest label. The exceptional case in which erasure removes the entire left child is correctly excluded by maximality and the ordering of child representatives.
- Independently enumerated all 15 actual five-leaf binary trees using the graph-distance oracle and compared their omitted-leaf quartet codes with the literal Lean `fiveCode` table: the two sets are exactly equal. The local determinacy and three-link orientation arguments are sound, with every joint restriction using at most six leaves.
- Checked detector observation-invariance, both detector outcomes, the conditional bounded-learner reduction and its arithmetic budget. The oriented-query worst case is exactly `1 + 4 + 4 + 3 = 12` raw oracle calls.
- Checked the clade/LCA reconstruction argument under the explicit binary hierarchy assumptions.

## Pinned API and Python cost checks

Reviewed the dependent recursion, finite-set embedding/injectivity, disjointness, subset and finite-decision uses against the pinned Mathlib interface (`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, Lean `v4.37.0-rc1`). No source-level API mismatch was identified in the bounded pass; elaboration remains untested.

The Python reconstruction uses cached representatives in `_Node`, constant-time joins and a single insertion path. Its repeated working operations and oracle calls are quadratic in the number of taxa. Quartet/set scans in the learner have bounded size, at most six labels. Full recursive leaf-set scans and full graph-distance construction occur in the **test oracle**, not in the learner. Final tree conversion visits each node once. No hidden cubic repeated leaf-set scan was found. This operation count treats labels and the bounded-size restriction oracle as the stated unit-cost interface; it is not a formal RAM refinement proof.

## Concrete formal boundaries

The manuscript's bounded-learner theorem must retain its explicit assumptions that one common learner `L` has the stated depth bound and is correct for **both** hidden objects. `Adaptive.lean` proves the detector's behavior under the correctness equations `run L p₀ = o₀` and `run L p₁ = o₁`; its `25K` theorem is arithmetic accounting for the assumed per-oriented-query bound.

The visible formal targets do **not** yet assemble the entire concrete two-tree learner. In particular, they do not construct the bounded decision tree from the full repeated-insertion schedule, prove all restriction/oracle-preservation steps across that schedule, connect `NodeTree` rooted triples to the `LocalFive` quartet-profile interface under arbitrary relabeling, or implement and verify the complete oriented lifted learner consuming unordered joint restrictions. `Insertion.lean` proves an actual individual insertion step and its cost; `Local.lean` proves local orientation transport. These are substantive components, but their complete orchestration remains an explicit formal boundary, in addition to the separate Python/RAM refinement boundary.

No mathematical defect was found in those components or in the described complete reconstruction algorithm. The mathematical algorithm proof and exact Python validation should remain clearly distinguished from an end-to-end kernel-verified concrete learner.
