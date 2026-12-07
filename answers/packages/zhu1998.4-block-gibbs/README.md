# A Bayesian block model for multiple sequence alignment

Answer package for [zhu1998.4](../../../questions/zhu1998.4.json). The [paper](docs/paper.pdf) constructs an exact two-row specialization of Zhu, Liu and Lawrence's Bayesian block alignment and a multiple-alignment extension with exact individual Gibbs updates. It uses an explicit normalized column likelihood and a prior whose per-alignment mass depends on the block count. [Source audit](docs/sources.md)

The two-row model covers positive symmetric normalized joint substitution matrices and any nonempty prior on feasible counts. At three or more rows the convergence argument uses strictly positive weights on every feasible count. Marginal inference uses posterior sampling. General mixing rates and hard count caps in the multiple-alignment chain remain open.

The exact-arithmetic reference requires Python 3.10 or later and uses the standard library. It takes finite substitution joint matrices and works with ordered alignment masks and sequences. The example runs a short chain on three binary strings.

```sh
python scripts/block_gibbs.py
python checks/verify.py
```

The checker exhausts small alignment spaces, including a two-row count prior with a hole and row profiles with an empty row. It checks source likelihoods, every row conditional and traceback probability, transition normalization, exact detailed balance and positive-state connectivity. [Recorded results](checks/results.json)

Lean proves normalization of the column emission, equality with the two-row
source likelihood, reconstruction and uniqueness of row paths, and detailed
balance and stationarity of the random scan. The manuscript establishes the
full forward and traceback recurrence and finite-chain convergence.
The [standalone source archive](palomar-source.zip) contains the pinned local
Lean project, Comparator, paper, and exact checks.
