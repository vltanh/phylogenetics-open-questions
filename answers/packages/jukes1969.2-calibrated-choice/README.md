# Choosing homology searches at matched error budgets

For finite paired observations with specified class laws, one ranking maximizes recovery at every budget across settings exactly when the likelihood ratios never strictly reverse a pair. A residue model gives an exact minimax rule when the informative position is unknown. For empirical policies, interpolation gives a sharp coverage deficit across budgets. On the selected Figure 1b menus of Buchfink et al., DIAMOND ultra-sensitive minimizes the worst deficit with a threshold mixture chosen for each budget. The leader varies with the budget.

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Original question](../../../questions/jukes1969.2.json) · [Published comparisons](../jukes1969.2-homology-benchmarks/README.md)

## What the comparison measures

The error budget can be a number of false hits per query or a limit on the false fraction of aggregated classified hits. These choices differ. The model uses explicit positive and negative laws. The empirical example compares mixtures of the authors’ reporting thresholds at matched expected costs. It measures loss over the full tabulated range, including very high error rates.

## Reproduction

Run `python3 -B check.py` with Python 3.10 or later to check the [rational certificates](results.json) against the interpolation statements and the draft tables. For the full check, download the [Figure 1 workbook](https://static-content.springer.com/esm/art%3A10.1038%2Fs41592-021-01101-x/MediaObjects/41592_2021_1101_MOESM3_ESM.xlsx) and run `python3 -B check.py path/to/file.xlsx`. The script verifies the SHA-256 digest, checks the supporting lines against the worksheet and constructs matching mixtures for all competing points.

The data come from [Buchfink, Reuter and Drost (2021)](https://doi.org/10.1038/s41592-021-01101-x), Figure 1b ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). The derived values use the stored decimals as rationals. In each certificate `mix` gives the probability of choosing the second of the listed worksheet rows. Row zero denotes abstention. In `gaps` the outer method must match the inner method at every budget. The `competitor_row` witnesses the largest advantage of the inner method.

## Verification

[Ranking criterion](lean/HomologyChoice/Ranking.lean) · [Minimax rule](lean/HomologyChoice/Matches.lean) · [Menus](lean/HomologyChoice/Menus.lean) · [Deficit](lean/HomologyChoice/Boundary.lean) · [Sensitivity](lean/HomologyChoice/Transfer.lean) · [Unclassified pairs](lean/HomologyChoice/Labels.lean) · [Calibration](lean/HomologyChoice/Exchange.lean) · [Worksheet arithmetic](lean/HomologyChoice/Worksheet.lean)

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The audit covers the proof library and [Solution](lean/palomar/HomologyChoice/Solution.lean). The independent [Challenge](lean/palomar/HomologyChoice/Challenge.lean) contains statement placeholders.

The threshold and equality arguments use the [finite test construction](../ewens1972.3-joint-power/README.md). The rank argument uses the [exchangeable score bound](../ewens1972.5-conditional-calibration/README.md). Lean checks the mathematical statements and arithmetic at the supplied endpoints. The full source data comparisons run in Python. The paper describes the sampling models and benchmark labels.

## Proof map

| Declaration in `HomologyChoiceChallenge` | Manuscript or source |
|---|---|
| `cutoff` | Theorem 1, calibration at ties |
| `size_test` | Theorem 1, calibration at ties |
| `calibrate` | Theorem 1, calibration at ties |
| `optimal` | Theorem 1, optimality and equality |
| `equality` | Theorem 1, optimality and equality |
| `compatible` | Theorem 1, preservation of strict comparisons |
| `necessary` | Theorem 1, preservation of strict comparisons |
| `common_score` | Theorem 1, preservation of strict comparisons |
| `attainable` | Theorem 3, attainable interpolations |
| `candidates` | Theorem 3, attainable interpolations |
| `supporting` | Theorem 3, supporting line |
| `upper` | Theorem 3, supporting line |
| `envelope` | Theorem 3, comparison of all mixtures |
| `compare_all` | Theorem 3, comparison of all mixtures |
| `compare_pure` | Theorem 3, comparison of all mixtures |
| `edge` | Section 3, interpolation and global upper bound |
| `sharp_gap` | Theorem 3, verification of the sharp deficit |
| `transfer` | Section 3, measurement error |
| `bit_laws` | Theorem 2, minimax detection under unknown site conservation |
| `blend_value` | Theorem 2, minimax detection under unknown site conservation |
| `blend_bound` | Theorem 2, minimax detection under unknown site conservation |
| `oracle` | Theorem 2, minimax detection under unknown site conservation |
| `joint_worst` | Section 3, simultaneous worst completion |
| `completion` | Section 3, simultaneous worst completion |
| `fraction_ratio` | Section 1, false fraction among classified hits |
| `fraction_cost` | Section 1, linear cost for mixtures |
| `rank_count` | Section 1, null rank calibration |
| `monte_carlo` | Section 1, null rank calibration |
| `per_query` | Section 1, null rank calibration |
| `errors_per_query` | Section 1, observed errors per query |
| `classified` | Section 1, classified hit budget |
| `pairwise` | Section 4, arithmetic for published benchmarks |
| `profile` | Section 4, arithmetic for published benchmarks |
| `architecture` | Section 4, arithmetic for published benchmarks |
| `denominator_reversal` | Section 1, change of feasible policies |
| `blast_coverage` | Section 4, rounded values from the supporting segments |
| `blast_deficit` | Section 4, rounded values from the supporting segments |
| `very_coverage` | Section 4, rounded values from the supporting segments |
| `very_deficit` | Section 4, rounded values from the supporting segments |
| `ultra_coverage` | Section 4, rounded values from the supporting segments |
| `ultra_deficit` | Section 4, rounded values from the supporting segments |
