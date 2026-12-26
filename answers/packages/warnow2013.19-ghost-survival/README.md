# Detecting an unsampled basal donor from pairwise coalescence times

[Question](../../../questions/warnow2013.19.json) · [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/REPORT.md)

Under a pure panmictic multispecies coalescent, all pairwise survival curves become proportional after the sampled root, even with time-varying hazards. A single terminal recipient that sometimes follows an unsampled route older than the root breaks this relation. With at least three sampled taxa the marginal curves identify the recipient, root and sampled divergence ages, all native survival curves and the donor-age distribution. The right slope of the centered profile in the transformed clock gives the probability of a donor older than the chosen age. This works for discrete and continuous distributions, including those with unbounded support. The pulse time itself cannot be recovered with one lineage per sampled species.

A finite-locus test allows bounded dating errors and a specified number of outliers per pair. Its error bounds combine per-pair empirical deviations with the probability that the error assumptions fail. An order-statistic argument controls power without a positive lower bound on the ancestral hazard.

The distinction is between a panmictic species tree and a specified family of basal routes affecting a single recipient. Duplication and loss, ancestral population structure, transfers affecting several recipients and calibration of dating errors from finite alignments remain open.

## Verification

[Definitions](lean/GhostSurvival/Model.lean) · [Library](lean/GhostSurvival/Statements.lean) · [Challenge](lean/palomar/GhostSurvival/Challenge.lean) · [Solution](lean/palomar/GhostSurvival/Solution.lean) · [Comparator](lean/palomar/GhostSurvival/comparator.json) · [Alignment](lean/palomar/GhostSurvival/formalization.yaml) · [Archive](palomar-source.zip)

The Lake build and declaration-level axiom audit pass. Local Comparator accepted the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. From the package root run

```sh
sha256sum -c MANIFEST.sha256
python3 checks/package.py
python3 checks/verify.py
(cd lean && lake exe cache get && lake build && lake env lean scripts/Audit.lean)
python3 checks/comparator.py
```

The [finite checks](checks/verify.py) use exact rational curves for the contrast identities and mixture inversion. They compare a sweep over paired sorted lists with exhaustive evaluation including ties. Seeded triplet examples illustrate the decisions under perturbed dates and outliers.
