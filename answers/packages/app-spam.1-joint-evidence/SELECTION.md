# Selection and repository audit — November 30, 2026

Target: `app-spam.1` (2021). The catalog's exact question asks to combine the number of spaced-word matches and distance estimates into one phylogenetic placement method expressing uncertainty, like ML likelihood-weight ratios.

## Repository exclusions

- A current all-state GitHub PR search for `"app-spam.1"` returned no existing selected-ID PR.
- Broad full-PR search found overlapping **`leimeister2017.1` PR #416**, an exact reserved-probe correction for FSWM's selection bias. That result addresses calibration of a different measurement protocol, not an App-SpaM joint placement posterior. Its original greedy match selector is explicitly out of scope. It is credited, not duplicated.
- Broad search also found `hasan2022.1` PR #442 (correlated joint distance-vector covariance, but its Gaussian placement is a surrogate), `chan2014.3` PR #423 (mismatch-profile overlap), `pplacer.1` PR #76 (EDPL positioning uncertainty), and `multi-spam.1` (branch-length ascertainment). The present question is different: joint *within-read* match/distance evidence, uncertainty weights and exact dependence handling.
- Prior alignment-free placement PRs #363, #367, #369, #453, #457 and #470 address different IDs and are preserved. This package adds one new question directory only.

## Priority and status

The 2019 RAPPAS positional question `rappas.3` remains **Partial** after its substantial information-theoretic strengthening: unknown read offsets, indels and tree-parameter estimation are still excluded. The 2023 `epik.1` now has a claimed pruning algorithm with an explicitly partial formal proof, so merely repackaging it would have duplicated work.

`app-spam.1` is an older question with an explicitly stated missing *combined and calibrated* uncertainty component. **Blanke (2022) already implemented two LWR-like weighted placement heuristics** in dissertation Chapter 4.4; their reported accuracy was worse than default App-SpaM, and a count-plus-distance weighting method remained untested. The earlier uncertainty-output direction is therefore **partially answered in the literature**, not open wholesale. We pursued an exact finite model rather than claiming generic Bayesian normalization as novel or an unsupported real-data improvement. This scoped completion is **Partial** for the source question because the required likelihoods for actual HOXD70-filtered, overlapping and multiply matched SpaMs are not estimated by this package.

The search was scoped to GitHub all-state PR titles/bodies and targeted primary-publication discovery, not an exhaustive remote-blob scan in this continuation. The prior family audit was much broader, but no unperformed search is represented as newly performed here.
