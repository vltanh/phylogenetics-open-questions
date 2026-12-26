# Likelihood for known population fusions

**Literature.** Cavalli-Sforza and Edwards asked how to extend population-tree inference when one or two fusions occur at prespecified times and between specified populations. Pickrell and Pritchard explicitly credit this starting point and fit Gaussian allele-frequency admixture graphs in TreeMix. Their composite likelihood constitutes a published statistical answer. The package also gives a fully verified finite-state likelihood that permits general transitions depending on both parents. [Original source, pp. 552 and 568](https://doi.org/10.1111/j.1558-5646.1967.tb03411.x) · [TreeMix](https://doi.org/10.1371/journal.pgen.1002967) · [Companion manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

## Two different sampling models

TreeMix writes the drift at an admixed population as a weighted combination of parental contributions. Its Gaussian covariance calculation has a path-weight matrix whose rows give population responses to independent edge increments. Strimmer and Moulton also give a likelihood treatment for directed phylogenetic graphical models. The original article's chord coordinates are square roots of raw frequencies. Mixing parental frequencies produces coordinatewise weighted root-mean-squares in those coordinates. [Strimmer and Moulton](https://doi.org/10.1093/oxfordjournals.molbev.a026367) · [Peter](https://doi.org/10.1534/genetics.115.183913)

In the finite model the root has a prior, each ordinary node has a conditional distribution given its parent, and a fusion node has a conditional distribution given both realized parent states. For example, each founder copy independently draws from one parent with the admixture weight. With two founder copies, parental frequencies zero and one and equal weights, the probability of one copy of each allele is one half. Choosing a single parent for the whole node would give zero. The general marginalization algorithm accepts either model's explicit tables.

## Computing and fitting the likelihood

Construct an undirected graph by joining the two parents of each pulse. A minimum vertex cover gives the fewest distinct parent nodes that can supply one fixed donor per pulse. Enumerate their states and run ordinary pruning on the remaining parent tree, retaining an indicator at every fixed donor. Summing these pruning results gives exactly the full joint-state marginal. For (K) states and (d) donors, this takes (O(|V|K^{d+2})) arithmetic operations. Two pulses that share a parent admit a single donor. Disjoint parental pairs require two in this scheme.

The [Python implementation](checks/fusion.py) accepts topologically ordered parent lists, finite states, local transition tables or functions, and observations at arbitrary nodes. It uses exact rational arithmetic when provided rational probabilities. The included biallelic model has a finite founder count and fits unknown pulse weights on a grid. If pulse (h) uses (B_h) independent parental source choices and the mesh spacing is (1/m), the difference between the best evaluated event likelihood and the continuous optimum is at most (sum_h B_h/(2m)).

```sh
python3 checks/fusion.py
python3 checks/verify.py
```

The two-pulse example has joint likelihood 121/1944. Independent full assignment sums agreed with the pruning procedure for 60 networks. The checks also covered all two-pair overlap patterns on four labels and a grid-fit certificate. A discretized continuous model requires its own approximation analysis. The finite founder model supplies exact probabilities under its own sampling assumptions.

## Literature search and formalization

The repository and prior PRs were searched for the question identifier, hybridization, fusion, admixture graphs and cutset conditioning. The original paper, TreeMix, the directed graphical likelihood paper and the covariance follow-up are discussed in the manuscript. The Literature designation recognizes the existing solution to the original statistical-modeling question. The parent-cover formulation, finite-state proof bridge and grid bound are separately specified contributions in this package.

| Paper | Source |
| --- | --- |
| Theorem 1, actual pulse coordinates and two-copy example | [Main](lean/Fusion/Main.lean) |
| Theorem 2, donor choices and cover criterion | [Main](lean/Fusion/Main.lean) |
| Theorem 3, equality with exhaustive joint-state summation | [Main](lean/Fusion/Main.lean) |
| Theorem 4, linear covariance index formula | [Weights](lean/Fusion/Weights.lean) |
| Theorem 5, source-choice Lipschitz and mesh error | [Weights](lean/Fusion/Weights.lean) |

All twelve compared statements passed Lean, con-ron and nanoda. A transitive audit checked 130 declarations. The [Palomar files](lean/palomar/Fusion/) provide the independent Challenge, Solution, Comparator configuration and theorem alignment. [Credits](docs/CREDITS.md)

```sh
tectonic docs/paper.tex
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/Fusion/comparator.json
```

The standalone package is the whole question directory with its [license](LICENSE). The Lake root is `lean`, and the Comparator and metadata files are `lean/palomar/Fusion/comparator.json` and `lean/palomar/Fusion/formalization.yaml`.
