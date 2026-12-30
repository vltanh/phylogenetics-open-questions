# Error budgets and paired estimates for quartet reticulation tests

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Formal statements](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

Paired estimates of the same gene quartet provide error bounds and simultaneous tests for the star, tree and cut hypotheses. If the reports are independent with a common distribution conditional on a hidden locus state and the true topology is a mode, the overall error lies between half the disagreement probability and that probability. Directional disagreements bound each row of the error channel. Even with strict modes a tree and a cycle can yield identical reports. For a specified uniform conditional error cap the exact tree threshold is the middle frequency minus the smallest, and the cut threshold is the smaller adjacent gap.

The bounds use resolved quartets with a finite distribution of hidden states. The tests allow dependence across a fixed family of quartets at a locus and require independent loci with fixed marginal distributions. They control erroneous exclusion of true quartet hypotheses. Conditional independence and modal truth require justification for the estimator and experimental design. Neither consistency of graph reconstruction nor exact identification of the error rate is assumed.

## Paired reports

For each prespecified quartet supply a square table whose entry in row i and column j counts loci reported as topology i in the first panel and j in the second. Use the same topology order in both panels. The [example](checks/panels.json) contains synthetic tables, including a deliberately incompatible one.

```sh
python3 -B checks/panels.py checks/panels.json --delta 1/20
```

The family error probability is shared by all tables in the input. The output gives intervals for the true frequencies and overall error, upper bounds on conditional error and the hypotheses still compatible with the frequency box. The tree and cut lists index the exceptional coordinate from zero. An empty list rejects the corresponding union. A flagged table receives no topology decision.

## Population calculations

```sh
python3 -B checks/error_regions.py 1/2 3/10 1/5 --epsilon 1/10
python3 -B checks/classify_channels.py 1/2 0 1/2 1/2 1/2 0 0 1/2 1/2
```

The region command returns a tree witness at the threshold and an interior cycle witness for the same observed vector. The channel command tests the equality lines and tree spokes separately.

Allman, Baños, Rhodes and Wicke pose the calibration question. Baños provides the quartet formulas, Zhang and Mirarab study biased resetting, and Hoeffding supplies the bounded-sum inequality.
