# SDM: an exact ambiguity and linear constraints that remove it

**Question:** `sdm.3` (Criscuolo et al., 2006), new linear constraints for SDM calibration. **Status:** partial answer, with an arbitrary-size characterization and an executable exact calibration algorithm. Related implication: positive reweighting (`sdm.2`) cannot remove the identified ambiguity. The incomplete-matrix NJ direction (`sdm.1`) already has a direct 2008 follow-up; see the source audit.

## Result

Use `r ≥ 2` disjoint four-taxon cores. The hub contains all cores; spoke `p` contains core `p` and the same satellites `x,y`. Every output pair is observed, and the quartet overlap graph is connected.

For exact source matrices `Δ_g = θ_g D` with positive rates and a resolved quartet in every core, the **entire** normalized zero-residual family has:

- `c = (r+1)/(1/θ_H + Σ_p 1/θ_p)` and uniquely determined factors `α_g=c/θ_g`;
- zero offsets on all core taxa;
- satellite offsets `a_xp=t_p`, `a_yp=−t_p`, with `Σ_p t_p=0`.

This gives exactly `r−1` free real coordinates. The original overlap count has positive slack `r+1`, so it misses this structural rank defect. More strongly, the same offset translations preserve the objective and normalizations for **arbitrary input matrices**: noise and positive weights do not restore uniqueness on this panel design.

For an explicit positive binary tree, every nonzero ambiguity violates four-point additivity. The complete output can still be an ordinary metric, arbitrarily close to the correct tree metric. Each deformed source can retain its own topology and positive branch lengths. For the ten-taxon example the decisive sums are `9, 11+2ε, 11−2ε`.

Adding `a_xp=a_yp` on the `r−1` nonreference spokes gives a unique correct fit. Every anchor is necessary within this displayed family. Observed quartet contrasts determine the scales directly, yielding the reference algorithm below.

## Files and use

- `docs/paper.tex` — complete draft manuscript and theorem map.
- `docs/paper.pdf` — rendered manuscript.
- `docs/source-audit.md` — exact source interpretation, prior-work audit, and limits.
- `lean/SDMGauges/` — definitions and proof drafts.
- `lean/palomar/SDMGauges/` — independent Challenge, Solution, comparator, and metadata.
- `src/calibrate.py` — exact rational calibration for the stated panel family.
- `checks/verify.py` — independent graph distances, original SDM objective, full incidence matrix ranks, and algorithm checks.
- `checks/example-input.json`, `checks/example-output.json`, `checks/results.json` — reproducible example and verification results.

Run from this directory:

```bash
python src/calibrate.py checks/example-input.json --output /tmp/sdm-calibrated.json
python checks/verify.py
python lean/scripts/check_sources.py
```

The calibrator uses only Python's standard library. The independent rank checks use SymPy. The algorithm accepts integer or fraction-string distances and rejects inputs failing exact overlap compatibility. It is an exact-model reference, with no claim of noisy-data statistical accuracy. Calibration takes `O(r)` arithmetic operations; processing the dense hub/output takes `O(r²)`. No bit-complexity bound is formalized.

## Proof status and exact scope

**Source-reviewed, uncompiled Lean draft.** No Lean installation, compilation, kernel axiom audit, or comparator execution was performed. The package has no proof holes in proof modules or Solution and no custom axioms. The Challenge's intentional proof holes are independent submission targets. A prepared Palomar package is not a completed submission or acceptance.

The formal model contains the original taxon-specific offsets and both sets of offset constraints. It enumerates exactly the nontrivial repeated pairs for the explicit panel family; it does not assume the kernel being proved. The rate synchronization identity is derived from four observed core equations. Binary source trees are inductively constructed with full leaf coverage and injective labelling. The output formula is derived from actual source deformations.

Tree geometry uses binary leaf words and their path distance. Four-point failure is explicit; the standard general necessity of the four-point condition for abstract graph tree metrics is background, not a newly formalized graph-library theorem. The overlap-count formula is formalized after its counts are explicitly expanded from the panel definition. The full general incidence-counting machinery and the Python algorithm's runtime are not claimed as Lean developments.

The new constraints are justified for the proportional source model. They need not preserve arbitrary gene-specific pendant corrections. General sparse overlap identifiability, selecting well-conditioned anchors with noise, and statistical accuracy remain open here.

## Paper-to-Lean map

| Paper | Core declaration(s) in `SDMGauges` |
|---|---|
| Lemma 1: positive weights | `weighted_variance_zero_iff`, `score_zero_iff` |
| Theorem 2: arbitrary-data invariance | `raw_residual_invariant`, `raw_satellite_value_invariant`, `original_score_invariant`, `shift_preserves_normalization`, `shift_nontrivial` |
| Theorem 3: entire normalized kernel | `full_kernel`, `global_minimizers`, `scale_pos` |
| Corollary 4: free coordinates | `free_coordinate_parameterization` |
| Proposition 5: count obstruction | `overlap_count_slack` |
| Proposition 6: genuine tree and output | `tree_leaf_count`, `labelled_paths_are_leaves`, `every_leaf_is_labelled`, `leafPath_injective`, `tree_cores_resolved`, path-distance lemmas, `deformed_gauge_output`, `weighted_mean_constant` |
| Theorem 7: all nonzero gauges fail additivity | `every_nonzero_gauge_violates_four_point` |
| Positive source pendant lengths | `positive_pendant_lengths` |
| Proposition 8: arbitrarily small metric examples | `small_perturbations_are_metrics`, `rational_witness_sums` |
| Theorem 9: irredundant anchors | `anchors_fix_kernel`, `anchors_irredundant` |
| Proposition 10: exact calibration formula | `quartet_ratio`, `ratio_calibration` |

The independent checks passed for `r=2..8` (10–34 taxa). Full rational constraint ranks for `r=2..6` give nullities `r−1`; all tested raw SDM objective values are exactly zero, the chosen ambiguous outputs are metrics with a strict four-point violation, and the reference algorithm recovers the true scaled matrix. These checks support the universal draft proof but do not constitute its kernel verification.

## Prepared archive

`submission.zip` contains the complete source package, paper, checks, examples where applicable, and the repository license. `MANIFEST.json` lists file hashes. See `SUBMISSION.md` for the entry points and pending validation steps. The archive has not been submitted externally.
