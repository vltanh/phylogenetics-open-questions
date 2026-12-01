# Original-cherry tests do not certify InPhyNet backbones

**Question:** `inphynet.1` — alternative pairwise dissimilarities for a consistent displayed-tree backbone.
**Full question: Partial. Scoped results: Claimed.**
**Verification:** independent mathematical review and exact checks; admission-free Lean draft, uncompiled.

Theorem 1 of **InPhyNet version 5 (October 10, 2026)** says that testing strict four-point inequalities at each original cherry of a target tree suffices for neighbor joining to recover that tree. This directory gives a positive six-taxon tree metric that passes every stated test and forces a wrong first join. The tests identify the original cherries but can leave their connections unresolved. This matters when proposing new distance estimators: the source's original-cherry limiting condition alone does not certify consistency.

## Results

1. **Complete additive-input classification.** For every positive binary tree metric of a tree `U`, the tests at a pair hold exactly when that pair is a cherry of `U`. Thus the source criterion for a target `T` is precisely `Ch(T) ⊆ Ch(U)` on additive inputs.
2. **Exact additive-input repair.** Testing the complete quartet profile of `T` characterizes equality of the entire split encodings of `T` and `U`. The restriction to positive additive inputs is essential to the stated result.
3. **A strict, genuine metric obstruction.** On six taxa, the target is the caterpillar with splits `ab|cdef`, `abc|def`, `abcd|ef`; the input is a positive tree metric for the three-cherry tree with cherries `ab`, `cd`, `ef`. Every original test has slack at least 2, but `cd` is the unique first NJ join. All four complete tied runs return the other tree.
4. **A whole positive family.** Arbitrary positive pendant lengths are allowed. With positive central edges `α, β, γ` toward `ab, cd, ef`, the wrong pair `cd` is an NJ minimum exactly when `β ≥ max(α,γ)`, and uniquely so exactly when `β > max(α,γ)`.
5. **Sharp error tolerance for the first join.** Every symmetric zero-diagonal perturbation of the displayed matrix by less than `1/3` in the off-diagonal maximum norm remains a metric, passes every original test, and forces the wrong first join. An explicit metric on the boundary ties the first join. Sharpness concerns this unique-first-join certificate, not the largest possible region of eventual topological failure.
6. **Six is the minimum.** On four or five taxa, the original tests suffice for correct NJ topology, even for arbitrary real symmetric zero-diagonal dissimilarities. The proof controls the five-to-four-taxon reduction.

The general split facts and positive-additive NJ guarantee are classical and credited. The contribution is the precise obstruction to the stated InPhyNet criterion, its class-wide explanation, minimality, parameter region and sharp robust certificate. This is **not** a new AGID estimator or a biological inconsistency claim for AGID on the witness's target tree. InPhyNet v5 already proves a different AGID inconsistency result for some networks.

## Contents

- `docs/paper.tex`: research manuscript; rendered PDF supplied alongside by the PR workflow.
- `checks/verify.py`: independent exact graph/path and rational-arithmetic checks.
- `lean/CherryTests/{Defs,Geometry,Main}.lean`: mathematical definitions and proof draft.
- `lean/palomar/CherryTests/`: independent Challenge, Solution, Comparator configuration and v0.4 metadata.
- `RESEARCH.md`: repository/PR/literature audit and scope decisions.
- `SUBMISSION.md`: pinned Palomar handoff and pending verification gate.

## Run the non-compilation checks

```sh
python3 checks/verify.py
python3 lean/scripts/check_interfaces.py
```

The exact checker passes: **123** literal labeled binary trees, **11,259** ordered tree pairs, **4** complete NJ tie traces, **113** strict linear forms, exact radius **1/3**, and **64** positive family instances. The static audit passes all **27** target headers, byte-identical shared definitions, the dependency pin and the admission scan. These are not kernel-verification claims.

## Paper–Lean alignment

| Paper statement | Main Lean targets |
| --- | --- |
| Contrast identity and Theorem 1, cherry classification | `distance_contrast`, `tests_iff_supported`, `original_tests_iff_cherry` |
| Theorem 2, full additive quartet repair | `full_tests_iff_same_code` |
| Theorem 3, exact witness and all runs | `balanced_valid`, `target_valid`, `target_cherries`, `base_additive`, `base_metric`, `base_original_tests`, `base_wrong_join`, `all_nj_outcomes`, `target_not_an_outcome` |
| Theorem 4, complete positive family | `family_additive`, `family_original_tests`, `family_cherry_scores`, `family_wrong_minimum_iff`, `family_unique_wrong_iff` |
| Theorem 5, robust region and sharp boundary | `score_difference_bound`, `stable_obstruction`, `boundary_metric`, `boundary_tests`, `boundary_sharp` |
| Theorem 6, minimum six taxa | `four_minimum_correct`, `five_minimum_correct`, `five_reduction_preserves` |

The general formalization uses maximal compatible nontrivial split codes, the standard binary-tree representation. It does not reprove the graph–split representation theorem. The small-taxon targets prove the canonical four- and five-taxon forms and contraction; the paper explains relabeling. The nonempty-constraint InPhyNet application is audited against the published algorithm: Lean proves the cross-block fact but does not model full InPhyNet eligibility or reticulation bookkeeping. The Python checker is independent evidence, not a verified implementation refinement.
