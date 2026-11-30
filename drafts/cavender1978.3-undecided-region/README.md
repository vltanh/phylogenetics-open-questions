# Cavender 1978.3: certified noncommittal-region design

**Result status: Partial.** The stated randomized design problem is solved to any positive accuracy once the weighting of noncommitment is specified. The original broad question is not marked solved.

For the original fixed-parameter, independent-site CFN quartet model:

- **Uniform design certificate.** A rational finite-grid LP gives a lower bound `Lg` on optimal weighted noncommitment. Its explicit scaled rule is uniformly valid and has objective `(Δ + α Lg)/(α + Δ)`, where `Δ = 3N/(4m)`. The certified gap is at most `3N/(4mα + 3N)` for every sample size `N`.
- **Sharp calibration obstruction.** A two-column event has maximal wrong-topology probability `1/12`, but all 32 extreme branch-parameter combinations give at most `5/64`. The error underestimate is exactly a factor `16/15`. A single column cannot exhibit this failure.
- **Sharp sensitivity.** The one-column total-variation Lipschitz constant in the maximum norm on five flip probabilities is exactly `3`; the coordinate constants are `1/2, 1/2, 1/2, 1/2, 1`.
- **Minimax diagnosis.** Unrestricted worst-case noncommitment has optimum `1 − 3α/2` for `0 ≤ α ≤ 2/3`, attained by ignoring the observations. A meaningful design therefore needs specified weights, separated alternatives, or a different loss.

The decision rule uses four parsimony counts. Each topology is represented by an explicit permutation of informative outcomes before the **same** count encoder and rule. Branch probabilities remain fixed across the independent columns; adaptive branch selection is not substituted for the original model.

## Files

| Deliverable | Location |
|---|---|
| Five-page draft paper | [PDF](docs/paper.pdf), [LaTeX](docs/paper.tex) |
| Exact mathematical scope and remaining work | [STATUS.md](STATUS.md) |
| Literature and repository audit | [docs/source-audit.md](docs/source-audit.md) |
| Paper-to-Lean correspondence | [docs/theorem-map.md](docs/theorem-map.md) |
| Review and verification boundaries | [docs/review.md](docs/review.md) |
| Literal model and full proof drafts | [lean/QuartetDesign](lean/QuartetDesign) |
| Independent 24-target Challenge/Solution | [lean/palomar/QuartetDesign](lean/palomar/QuartetDesign) |
| Exact rational reference solver | [checks/design.py](checks/design.py) |
| Independent arithmetic checks | [checks/verify.py](checks/verify.py), [results](checks/verification.json) |
| Palomar archive and instructions | [submission.zip](submission.zip), [SUBMISSION.md](SUBMISSION.md) |

## Verification

Mathematical and Lean-source cross-review, exact finite arithmetic and primal/dual certificate checks were performed. The checks include 3,125 independent literal-spin/model comparisons, 33 corner/attainment cases, all coordinate sensitivity extrema, 648 grid-rounding cases and 341 complete word/count comparisons. Rational LP certificates are supplied for `(N,m) = (1,1), (2,1), (2,2)` at `α=1/20`.

**Lean is uncompiled.** No elaboration, kernel verification, executed axiom audit, Comparator/NanoDa run, external Palomar submission or independent human review is claimed. The proof library and Solution have no source admissions; the 24 intended holes are confined to Challenge. The design theorem takes a finite-grid optimum as an explicit input. The rational LP solver is Python, not a Lean-certified solver.

Run the finite checks and package audit:

```bash
python checks/verify.py
python checks/design.py --n 2 --m 2 --alpha 1/20 --out checks/certificate-n2-m2.json
python checks/audit_package.py
```

The general discretization, rejection-option and rational-LP principles are classical and cited in the paper. The proposed specialized statements require independent novelty review. The full 1978 paper and erratum were inaccessible; the exact historical question is retained from the catalogue, and the model used here is explicit.

The initial prior-work audit checked **308 remote branch trees and 286 PR titles/descriptions**, plus available question-path history; no earlier attempt at this exact question was found. A final check of 30 newly visible PRs found no candidate identifier. Related questions already worked in the repository were excluded.
