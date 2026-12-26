# What false-positive SNP oracles reveal about level-1 networks

With independent site-and-call pairs, the set of semi-directed level-1 topologies compatible with the observable law is pointwise consistently estimable by guarded polynomial sign tests. Recovery across that law's equivalence class is possible exactly for a singleton set. Any positive per-pattern false-positive cap allows distinct quartet trees with identical laws even under perfect recall. An unknown common false-positive rate can instead be eliminated by comparing accepted and raw split probabilities. A frequency filter handles pattern-dependent errors under a sharp signal margin.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/warnow2025.1.json) · [Sources](RESEARCH.md)

## Scope

Resolution for the source class of binary level-1 networks with cycles of length at least five and independent site-and-call pairs. The compatible-set procedure covers fixed semialgebraic restrictions on unknown oracle and network parameters. It can be computationally expensive. The contrast rule requires a missing split of positive raw mass and positive genuine signal above the common false rate on every displayed split.

## Checks and proof map

Run `python3 -B checks/verify.py` to enumerate quartet histories, verify the finite-branch distance and check the filter and calibrated comparison. The [archive](submission.zip), [checksum](submission.zip.sha256) and [manifest](MANIFEST.sha256) identify the source package.

In `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [Challenge](lean/palomar/SnpOracleNoise/Challenge.lean) contains comparison statements with proof placeholders. The [Solution](lean/palomar/SnpOracleNoise/Solution.lean) imports [Main](lean/SnpOracleNoise/Main.lean) independently. The audit checks the library and Solution. The [Comparator configuration](lean/palomar/SnpOracleNoise/comparator.json) specifies the targets.

Lean proves the exact quartet law, least cap, mass equality, finite-branch total variation, randomized testing bounds, frequency filter, two-change union bound given pair bounds, contrast inequalities and consistency of decisions from finitely many polynomial signs. The manuscript gives the graph and sequential exposure arguments, uses real quantifier elimination to construct the tests and applies the published clean reconstruction results. The rational examples run separately.

[Defs](lean/SnpOracleNoise/Defs.lean) encodes quartet histories and finite samples. The internal split is 01|23 when `alternate` is false and 02|13 otherwise. [Rule](lean/SnpOracleNoise/Rule.lean) uses real multivariate polynomials on a finite observable alphabet. Its decoder may return the whole set of compatible topologies. For stage `r`, `signRisk` uses the first `r^6` columns with a zero interval of radius `1/r`. The recovery algorithm need not know the population law.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `acceptance_overlap` | [Interval](lean/SnpOracleNoise/Interval.lean) | Lemma 1, call intervals |
| `reset_probabilities` | [Reset](lean/SnpOracleNoise/Reset.lean) | Theorem 2, reset distribution |
| `raw_normalized` | [Laws](lean/SnpOracleNoise/Laws.lean) | Section 2, history masses and laws |
| `snp_range` | [Laws](lean/SnpOracleNoise/Laws.lean) | Section 2, history masses and laws |
| `observed_law` | [Laws](lean/SnpOracleNoise/Laws.lean) | Section 2, history masses and laws |
| `exact_cap` | [Cap](lean/SnpOracleNoise/Cap.lean) | Theorem 2 and Section 3, sharpness |
| `arbitrarily_small_noise` | [Cap](lean/SnpOracleNoise/Cap.lean) | Theorem 2 and Section 3, sharpness |
| `sharp_margin` | [Cap](lean/SnpOracleNoise/Cap.lean) | Theorem 2 and Section 3, sharpness |
| `raw_variation` | [Raw](lean/SnpOracleNoise/Raw.lean) | Theorem 3, raw distance |
| `overlap` | [Testing](lean/SnpOracleNoise/Testing.lean) | Theorem 3, product overlap and testing |
| `normalized` | [Testing](lean/SnpOracleNoise/Testing.lean) | Theorem 3, product overlap and testing |
| `productsTV` | [Testing](lean/SnpOracleNoise/Testing.lean) | Theorem 3, product overlap and testing |
| `testing_overlap` | [Testing](lean/SnpOracleNoise/Testing.lean) | Theorem 3, product overlap and testing |
| `testing_bound` | [Testing](lean/SnpOracleNoise/Testing.lean) | Theorem 3, product overlap and testing |
| `finite_branch_exact` | [Finite](lean/SnpOracleNoise/Finite.lean) | Theorem 3, common conditional calls |
| `finite_branch_pair` | [Finite](lean/SnpOracleNoise/Finite.lean) | Theorem 3, common conditional calls |
| `recover_filter` | [FilterMass](lean/SnpOracleNoise/FilterMass.lean) | Theorem 4, empirical split frequencies |
| `two_change_bound` | [FilterMass](lean/SnpOracleNoise/FilterMass.lean) | Corollary 5, pair union bound |
| `frequency_control` | [FilterMass](lean/SnpOracleNoise/FilterMass.lean) | Theorem 7, simultaneous cell control |
| `separation_by_contrast` | [Calibrate](lean/SnpOracleNoise/Calibrate.lean) | Theorem 6, comparison of accepted and raw mass |
| `robust_contrast` | [Calibrate](lean/SnpOracleNoise/Calibrate.lean) | Theorem 6, comparison of accepted and raw mass |
| `polynomial_bound` | [Signs](lean/SnpOracleNoise/Signs.lean) | Theorem 7, consistency from polynomial tests |
| `sign_sample_bound` | [Signs](lean/SnpOracleNoise/Signs.lean) | Theorem 7, consistency from polynomial tests |
| `eventually_guarded` | [Signs](lean/SnpOracleNoise/Signs.lean) | Theorem 7, consistency from polynomial tests |
| `consistent_decision` | [Signs](lean/SnpOracleNoise/Signs.lean) | Theorem 7, consistency from polynomial tests |
| `no_positive_cap` | [Main](lean/SnpOracleNoise/Main.lean) | Section 2, testing consequences |
| `finite_branch_risk` | [Main](lean/SnpOracleNoise/Main.lean) | Section 2, testing consequences |
