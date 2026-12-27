# Statistical setting

[Solís-Lemus and Ané](https://doi.org/10.1371/journal.pgen.1005896) ask whether a proposed number of hybridizations is adequate. [Cai and Ané](https://doi.org/10.1093/bioinformatics/btaa863) provide a test for a candidate network. Their [QGoF implementation](https://juliaphylo.github.io/QuartetNetworkGoodnessFit.jl/stable/man/gof/) addresses dependence across quartets. A fitted candidate belongs to a larger model class. Rejecting one member leaves the fit of the other members undecided.

The [manuscript](docs/paper.pdf) takes an infimum over this class. It uses [universal inference](https://arxiv.org/abs/1912.11436), [marginal likelihood ratios](https://arxiv.org/abs/2009.00848), [composite likelihoods](https://arxiv.org/abs/2106.14399) and [arithmetic merging](https://arxiv.org/abs/1912.06116). An individual [cut-quartet test](../nanuq.3-dependent-quartet-evidence/docs/paper.pdf) has a different target and stopping rule.

The local likelihood calculation uses the [stochastic image of a four-cycle](https://doi.org/10.1007/s11538-018-0485-4) and [multinomial order restrictions](https://doi.org/10.1080/01621459.1978.10480028). In each ordered cycle its nondisplayed category has the smallest probability. Freely choosing the order independently in every row fills the simplex in the closure. That marginal relaxation loses all power for the supplied saturated envelope.

## Network model

The [whole-gene-tree calculation](https://github.com/vltanh/phylogenetics-open-questions/tree/18e911ed61f080e9a5c7076a983106d99ea195f0/answers/packages/yu2014.1-whole-gene-likelihood) supplies positive likelihood circuits. The included WholeGeneML modules, [gene-tree compiler](checks/genes.py) and [arithmetic tape](checks/tape.py) use that revision. Each lineage independently chooses a parent at a hybrid. Branches carry nonnegative durations in coalescent units. The design can reuse coordinates, and each interior coordinate vector must be admissible. Parameters tied by a common clock may violate this condition.

One sampled lineage per taxon and correctly observed gene quartets give the intended CF application. The general statistical bound needs the stated positive marginal identity. Informative missingness, gene-tree inference error and linkage across sampled loci can change the marginals. The grid fits a common table across rows, but the test has no general power guarantee and does not identify the historical network.
