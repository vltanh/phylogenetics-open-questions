# Root asymmetry and identifiability of strand-symmetric phylogenies

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources](docs/SOURCE_AUDIT.md) · [Formalization](docs/FORMALIZATION.md) · [Local checks](SUBMISSION.md)

**Claimed** for [kaehler2017.1](../../../questions/kaehler2017.1.json) and [kaehler2017.6](../../../questions/kaehler2017.6.json).

## What the observations determine

For two taxa with positive DNA root weights and positive nonsingular strand-symmetric transitions, a fit is identifiable up to hidden-state permutations exactly when its complement ratios are distinct. Every exceptional root gives a continuous family of inequivalent alternatives with identical joint probability tables. Fixed descendant emission channels preserve the ambiguity.

For a branching root the reconstruction theorem requires distinct ratios only at the root. Transition matrices are nonnegative, stochastic, invertible and strand-symmetric. Paths ending at a lower branching clade must mix some rows. Pair tables determine which leaves diverge at the root. Outgroup triples recover lower clades and path channels up to consistent permutations commuting with complementation. Row-order anchors fix the literal states. A [DNA example](lean/StrandFibres/Trio.lean) has an internal marginal violating Kaehler’s all-node asymmetry condition.

## Exact calculations

```sh
python3 -B checks/fibres.py checks/demo.json
python3 -B checks/score.py checks/pairs.json
```

The [fibre example](checks/demo.json) uses rows and columns in A, C, G, T order. Rational strings keep comparisons exact. The certificate contains the perturbation, interval and joint distribution.

The [pair example](checks/pairs.json) lists tables in lexicographic order of taxon indices. For the tree with cherry `a,b` and outgroup `c`, the score is maximal on `a,c` and `b,c`. This criterion uses population probabilities. Sampling error and estimation from alignments require separate analysis.

The mathematical review is AI assisted. Lean, verified Con-Ron and NanoDa check the formal statements. The [proof map](docs/FORMALIZATION.md) describes the model interface.
