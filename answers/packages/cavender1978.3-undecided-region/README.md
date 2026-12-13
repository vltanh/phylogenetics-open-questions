# Cavender 1978.3: certified noncommittal-region design

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

**Partial answer to `cavender1978.3`.** For randomized decisions on quartet parsimony counts, minimax regret measures excess noncommitment against the best uniformly valid procedure at each law. At one site and $0\le\alpha\le2/3$ the exact optimum is $\tfrac34(\min\{5\alpha/2,(5\alpha+1)/4,\alpha+1/3\}-3\alpha/2)$. For $N$ independent sites the grid $j^2/(2m^2)$ yields additive gaps at most $15N/(1+m^2)$ for regret and $5N/(1+m^2)$ for weighted abstention.

Minimax regret needs no weights on tables and compares only rules obeying the same global error constraint. The results use randomized quartet rules, a fixed branch vector across independent CFN sites and a prescribed error level. They leave the exact deterministic design and the choice among losses open.

## Choosing a rule

Regret compares commitment probabilities at the same law. The competing rule can depend on the law, but must meet the error limit everywhere. At level $1/20$ with one observation, the minimum regret is $3/80$. The constant rule that minimizes worst-case abstention has regret $1/20$.

The grid `j²/(2m²)` permits one common scale factor $(1+1/m^2)^{-5N}$ for all constraints. For regret the solver first computes the best attainable commitment at each grid law, then minimizes the largest deficit. Its `rule` field contains the scaled decision probabilities in count-table order. The optional uniform-grid design uses a different error certificate.

- **Uniform-grid design certificate.** A rational finite-grid LP gives a lower bound `Lg` on optimal weighted noncommitment. Its explicit scaled rule is uniformly valid and has objective `(Δ + α Lg)/(α + Δ)`, where `Δ = 3N/(4m)`. The certified gap is at most `3N/(4mα + 3N)` for every sample size `N`.
- **Sharp calibration obstruction.** A two-column event has maximal wrong-topology probability `1/12`, but all 32 extreme branch-parameter combinations give at most `5/64`. The error underestimate is exactly a factor `16/15`. A single column cannot exhibit this failure.
- **Sharp sensitivity.** The one-column total-variation Lipschitz constant in the maximum norm on five flip probabilities is exactly `3`; the coordinate constants are `1/2, 1/2, 1/2, 1/2, 1`.
- **Minimax diagnosis.** Unrestricted worst-case noncommitment has optimum `1 − 3α/2` for `0 ≤ α ≤ 2/3`, attained by ignoring the observations. A meaningful design therefore needs specified weights, separated alternatives, or a different loss.

The decision rule uses four parsimony counts. Each topology is represented by an explicit permutation of informative outcomes before the **same** count encoder and rule. Branch probabilities remain fixed across the independent columns; adaptive branch selection is not substituted for the original model.

## Files

| Deliverable | Location |
|---|---|
| Paper | [PDF](docs/paper.pdf), [LaTeX](docs/paper.tex) |
| Exact mathematical scope and remaining work | [STATUS.md](STATUS.md) |
| Literature and repository audit | [docs/source-audit.md](docs/source-audit.md) |
| Paper-to-Lean correspondence | [docs/theorem-map.md](docs/theorem-map.md) |
| Review and verification boundaries | [docs/review.md](docs/review.md) |
| Literal model and full proofs | [lean/QuartetDesign](lean/QuartetDesign) |
| Independent Challenge/Solution | [lean/palomar/QuartetDesign](lean/palomar/QuartetDesign) |
| Exact rational reference solver | [checks/design.py](checks/design.py) |
| Independent arithmetic checks | [checks/verify.py](checks/verify.py), [results](checks/verification.json) |
| Palomar archive and instructions | [submission.zip](submission.zip), [SUBMISSION.md](SUBMISSION.md) |

## Verification

Lean derives nonnegative coefficients from the quartet experiment, proves the multiplicative risk and weighted design bounds and transfers each regret comparison. It verifies the one-site envelope inequalities and symmetric witness conditions. The law-by-law reduction, interpolation of oracle witnesses and linear program implementation are outside these targets.

The checks compare literal flip laws and count distributions, test the regret witness at each corner and verify exact primal and dual equality.

```sh
python checks/verify.py
python checks/design.py --n 1 --m 1 --alpha 1/20 --regret
python checks/design.py --n 2 --m 2 --alpha 1/20 --squared
python checks/audit_package.py
```

The historical question follows the catalogue transcription. The [source audit](docs/source-audit.md) records access limits for the original article and erratum.
