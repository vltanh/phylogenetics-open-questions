# Selection and evidence

## Duplicate audit

The main catalogue blob (sha 50a1da98a46b37e1828da75c20c819fc547e8276) contained 6,598 entries. Filtering theoretical open problems with status open, no draft path and no entry in the PR path map produced 823 candidates. Search of repository code, all-state PRs and branch names for fischer2023-balance.46, minimum-height and height-count found no existing package at the time of selection (bounded search; concurrent work is possible).

Older candidates were not reworked: Yule 1925.2/.3 had prior screening, Farach 1995.1 had an existing partial investigation, Needleman 1970.1 had active branches, and Cavalli-Sforza 1967.12 already had a claimed draft on research/cavallisforza1967-12-positive-ols. These are excluded to avoid duplicate PRs. The present question is younger but admits a complete finite-sum answer in one pass.

## Literature

- https://treebalance.wordpress.com/maximum-depth/ — the authors' companion statement: minimum height and a recurrence already known (Walter 2022; Fischer et al. 2023, Theorems 23.8–23.9 and Remark 23.2); full characterization and closed formula reported incomplete.
- https://doi.org/10.1007/978-3-031-39800-1 — original book; full chapter not accessible in this pass.
- https://pmc.ncbi.nlm.nih.gov/articles/PMC10959814/ — classical unordered-pair generating function, equation (2), for unrestricted shapes.
- https://doi.org/10.1007/s11538-025-01538-7 — recent height and unordered shape enumeration context.

Searches included bounded height, Wedderburn–Etherington, unordered binary tree height enumeration, Walter 2022 and minimum-height tree shapes. The explicit compressed finite array sum was not located; priority remains provisional. A closed finite sum is the interpretation adopted, not a product or fixed number of elementary operations.

## Reproduction result

The exact Python script was run for heights 0–5, and all 63 positive-size coefficients matched both the published recurrence and direct canonical shape enumeration. Totals of shapes at heights 0–5: 1, 2, 4, 11, 67, 2279. Deficits 0–3 matched the formulas at heights 2–5. This is corroboration, not proof for arbitrary height.

The Lean code and independent Challenge/Solution statements have been source-reviewed only. No Lean compilation, kernel verification, Comparator, NanoDa, or metadata-schema validation was performed. The LaTeX source is supplied; a rendered PDF was not produced. No Palomar submission was performed. The orbit, array compression and near-perfect results are manuscript proofs, not yet fully formalized. See the manuscript for the exact scope.
