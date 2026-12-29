# A consistent displayed-tree metric for InPhyNet and the limits of cherry tests

[Question](../../../questions/inphynet.1.json) | [Manuscript](docs/paper.pdf) | [Model and sources](RESEARCH.md)

For independent complete gene trees under the network multispecies coalescent, thresholded quartet frequencies select a fixed displayed tree of a generic binary level-1 network with probability tending to one. Its unit-edge distance satisfies Definition 7(a) and gives correct neighbor joining. An exact quartet tie shows that no method based on unrooted topologies can be consistent at every parameter point. A six-taxon metric refutes Theorem 1 of InPhyNet version 5.

## Compute the metric

Use `python3 checks/verify.py counts.json`. Supply the number of taxa and one row per four-set in increasing order of labels from 0 to `n-1`. Each row ends with counts of `ab|cd`, `ac|bd` and `ad|bc`, in that order, with a common positive total.

```json
{"n":4,"counts":[[0,1,2,3,200000,400000,400000]]}
```

The example gives split `01|23` even though it is least frequent. Output includes the distance matrix `D`, the nontrivial split sides away from 0 and `fallback`. A true flag indicates that the decoder used a fixed caterpillar because the estimated profile failed a check. A false flag does not certify accuracy at finite sample size.

## Reproduce the checks

```sh
python3 checks/verify.py
python3 lean/scripts/check_interfaces.py
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/CherryTests/comparator.json
```

The Python checks use exact rational arithmetic, weighted graph paths and all-ties NJ enumeration. The network tests use synthetic counts and compare the decoder to explicit edge deletions on cycles, including pairs of cycles sharing a bridge.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

## Coverage

Lean proves the additive and finite NJ results in split coordinates, including the canonical small-taxon reductions. It proves the frequency and sector tests, order criteria, minimal-cluster formula, unit metric margins, error transfer for any deterministic decoder, tie example arithmetic and limit contradiction. The graph argument that the particular decoder chooses a display, the coalescent formulas, concentration, classical additive NJ recovery and the InPhyNet eligibility application are manuscript steps.

| Paper statement | Main Lean targets |
|---|---|
| Contrast identity and Theorem 1, cherry classification | `distance_contrast`, `tests_iff_supported`, `original_tests_iff_cherry` |
| Theorem 2, full additive quartet repair | `full_tests_iff_same_code` |
| Theorem 3, exact witness and all runs | `balanced_valid`, `target_valid`, `target_cherries`, `base_additive`, `base_metric`, `base_original_tests`, `base_wrong_join`, `all_nj_outcomes`, `target_not_an_outcome` |
| Theorem 4, complete positive family | `family_additive`, `family_original_tests`, `family_cherry_scores`, `family_wrong_minimum_iff`, `family_unique_wrong_iff` |
| Theorem 5, robust region and sharp boundary | `score_difference_bound`, `stable_obstruction`, `boundary_metric`, `boundary_tests`, `boundary_sharp` |
| Theorem 6, minimum six taxa | `four_minimum_correct`, `five_minimum_correct`, `five_reduction_preserves` |
| Theorem 7, frequency calls | `singleton_call`, `double_call`, `stable_difference`, `stable_call` |
| Theorem 7, sector and cluster tests | `swap_rule`, `double_swap`, `four_resolutions`, `end_characterization`, `endpoint_order`, `cluster_formula` |
| Theorem 7, metric and error transfer | `unit_metric`, `unit_margin`, `unit_cherry`, `cherry_margin`, `uniform_decode`, `metric_consistency` |
| Theorem 8, impossibility | `flat_parameters`, `direction_conflict`, `conflicting_limits` |
