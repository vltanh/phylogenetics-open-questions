# Phylogenetic diversity at a coverage target

For a fixed tree with category-labelled marks, `coverage_curve` computes exact rooted or unrooted PD moments by sample depth. Use `at_coverage` to select every matching depth or interpolate between adjacent depths. Use `first_crossing` to stop a random ordering when the current estimate first reaches a target. It reports the probability of failure and the PD moments conditional on success, both pooled and indexed by depth.

- [Manuscript](docs/paper.pdf) and [equations](docs/paper.md)
- [Proof scope and reproduction](docs/REPORT.md)
- [Reference implementation](checks/coverage.py)
- [Lean targets](lean/palomar/PDCoverage/formalization.yaml)

Run `python3 -B checks/verify.py` with Python 3.10 or later. From `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The archive checksum is in `submission.sha256`.
