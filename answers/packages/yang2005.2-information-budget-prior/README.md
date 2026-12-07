# An information budget for shrinking branch priors

The prior allocates a common budget in units of one-site Fisher
length. The nominal scale of each fitted edge depends on the
alignment length, the number of fitted internal edges and an
upper bound on that edge's Fisher information. A shared collapsed
law gives a finite-sample posterior variation bound. Consistency
holds for fixed, separated alternatives in the stated boxes.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Verified statements](docs/theorem-map.tsv) and [Lean proofs](lean/InformationBudget/Results.lean)
- [Standalone Lean source](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

The exact calculator reports rational envelopes on toy binary
trees for the fixed Jukes–Cantor model. It also reports numerical
prior scales and truncated means.

```sh
python -B checks/information.py checks/quartet.json
python -B checks/verify.py
python -B checks/verify_independent.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

Lean proves the group-shift and finite Fisher inequalities,
the square-root path and iid variation bounds, the finite
posterior calibration, the edge-budget identity and the odds
limit under the stated likelihood bound. The manuscript derives
the continuous-prior, common-mixture and separated-design
claims.
