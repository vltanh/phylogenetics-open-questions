# Inferring internal blob structure from noisy loci

For independent loci with a fixed finite report alphabet, a uniform estimator of an internal network feature exists at error at most $1/8$ exactly when the observed laws of differently labelled parameters have positive uniform Hellinger separation. Explicit single-blob networks of level $r$ with fair inheritance have exact optimal errors $(1-2^{-r})^M/2$ for displayed metric trees and $(1-2^{-r}(1-e^{-\tau}))^M/2$ for dated genealogies. At $\tau=\log 2$, rooted or unrooted topologies need order $2^r$ loci, while a fixed quartet needs order $4^r$. A noisy cherry report quantifies the transition between the rates.

[Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Statement map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

## Scope

Uniform inference concerns a specified family of laws including the noise channel and arbitrary nuisance parameters. The finite-alphabet upper bound depends on alphabet size. The explicit rates concern equal-prior testing of a promised binary network pair with one sample per taxon and independent loci. The levels above one admit consecutive reticulations. The replacement-noise calculation concerns cherry reports, and no universal rate for sequence reconstruction is assumed.

Lean proves the finite graph and routing results, displayed risk, dated report risk, survival integral, cherry and noise bounds, quartet laws and risk, histogram moments and the separation criterion. The manuscript connects the coalescent to these finite experiments, proves the topology interpretation of the cherry reports and explains the conditional sequence channel. Independent checks enumerate small switching graphs, Kingman mergers and optimal count decisions.

## Testing a promised pair

Pass the counts for `ab|cx`, `ax|bc` and `bx|ac` in that order. The [likelihood rule](checks/quartet_test.py) favors the larger discordant count and breaks ties fairly.

```sh
python3 -B checks/quartet_test.py 16 5 4
```

For cherry reports the analogous rule compares the counts for `ax` and `bx`. When reports are completely replaced by uniform noise, any rule has equal-prior error one half.

TINNiK poses the inference question. Pardi and Scornavacca discuss indistinguishable network structures. Frohn and colleagues study finite-data guarantees for binary level-one networks. The testing argument uses standard Kingman rates, likelihood comparison, affinity and empirical second moments.
