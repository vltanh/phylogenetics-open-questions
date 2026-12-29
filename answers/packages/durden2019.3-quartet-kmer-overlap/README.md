# Quartet topology ambiguity from expected k-mer distances

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

For each fixed word length k ≥ 2 and sequence length m ≥ k, distinct quartet splits give the same vector of expected squared distances between k-mer count vectors on a nonempty open set. The intersection of the images has dimension six. This answers [Durden and Sullivant’s](https://doi.org/10.1007/s11538-018-0399-1) generic topology question for quartets (`durden2019.3`) in the negative.

Both fits can have positive finite branch lengths, arbitrarily short internal branches and arbitrarily long pendant branches. Their population sizes can lie arbitrarily close to any prescribed positive value, on opposite sides. Each split has an open set of parameters admitting a competitor. For known common population size the resolved splits are distinguishable for every k ≥ 1. Single letters distinguish them even with unknown population.

## Proof idea

Use the scaled population s = 8θ/3 and the path product x of branch fidelities. Up to an invertible affine change, the expected distance is given by

```text
F(k,s,x) = Σ(j=1..k) binomial(k,j) 3^j x^j / (1+j s).
```

The ratio of the population derivative to x times the path derivative extends to x = 0. At any population cut c > 0 its derivative there is 3(k−1)c/(1+2c)². Positivity orders the opposite-pair sums of the ratio for small pendant fidelities in the proportions 1, 2, 3, 4. Contrasts of these sums eliminate the pendant columns of the Jacobians at a common star. A single observation direction then resolves both splits and moves their populations in opposite directions. The inverse function theorem gives an open overlap.

## Scope

The model allows arbitrary branch lengths on an unrooted tree and one common population within each fit. The results concern expectations at a single word length. They do not address multiple word lengths observed together, clock constraints or full sequence laws. See [model provenance](docs/REPORT.md) for the precise question and [independent calculations](checks/VERIFICATION.md) for rational tests of actual competing fits.
