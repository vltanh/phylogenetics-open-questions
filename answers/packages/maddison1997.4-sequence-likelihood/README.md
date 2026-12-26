# Full-sequence species-tree likelihood for three species

## Maddison’s question

On p. 532, Maddison writes the likelihood of the sequence data as a product across loci. At each locus the factor averages the probability of the observed alignment over possible gene trees. A gene tree includes branch lengths, so its conditional distribution given the species tree depends on the durations and population sizes of species branches. The page credits Felsenstein with suggesting sampling gene trees by their coalescent probabilities to approximate this likelihood. [Maddison (1997), p. 532](https://best.phylolab.net/papers/1997Maddison.pdf#page=11).

## Published implementation

Zhu and Yang’s Eq. (5) gives that likelihood for three species. For alignment $X_i$ at locus $i$, species topology $S$, and continuous species-tree parameters $\Theta$, its factor is

$$
L_i(S,\Theta)=\sum_G \int p(X_i\mid G,t)\, f(G,t\mid S,\Theta)\,dt.
$$

Here $G$ is the gene topology and $t$ is its pair of coalescence times, which determine the gene-tree branch lengths under the molecular clock. The site patterns are counted within each locus under the Jukes–Cantor model. The sites at that locus share a gene tree, and loci have independent gene trees. The ancestral population sizes and species divergence times enter $f$. [Zhu and Yang (2021), Fig. 1 and Eqs. (2), (4) and (5), pp. 3994–3995](https://doi.org/10.1093/molbev/msab009).

The program 3s sums over the discrete gene-tree possibilities and uses two-dimensional Gaussian quadrature for $t$. It maximizes $\sum_i\log L_i(S,\Theta)$ numerically for each of the three rooted species topologies and selects the highest likelihood. Figures 2–3 report topology estimation experiments. Table 2 separately reports parameter estimates on a specified topology for two simulated data sets with 10,000 alignments of 250 sites each. [Zhu and Yang (2021), “The ML Method of Species Tree Estimation”, “Numerical Comparison of Different Methods” and Table 2](https://doi.org/10.1093/molbev/msab009).

The earlier 3s implementation of the no-gene-flow model $M_0$ admits two or three sequences per locus in any configuration among the three species. In particular, it can use loci with repeated sampling from one species. This broadens the set of data configurations for evaluating and optimizing the likelihood on a specified topology. [Dalquen, Zhu and Yang (2017), Eqs. (1)–(3) and “Implementation of Model M0 (No Gene Flow)”](https://doi.org/10.1093/sysbio/syw063).

## Scope of the sampling approach

Zhu and Höhna use an interim gene-tree prior $q(G,t)$ to fit each locus and then weight draws from its interim posterior by $f(G,t\mid S,\Theta)/q(G,t)$. This approximates the same relative sequence likelihood when the observation model is shared across the two steps and the proposal covers the required support. Their implementations use the factor in a species-tree posterior. They simulate trees with ten species and analyze empirical gibbon sequences. These experiments show finite use of a sampled likelihood for more than three species within Bayesian inference. [Zhu and Höhna (2025), Eqs. (4)–(5) and experiments](https://doi.org/10.1093/evolinnean/kzaf018).

The three-species likelihood search meets the request under its sampling and substitution assumptions. Search over more species by maximizing the sampled or integrated likelihood remains unresolved by the cited implementations. A likelihood of previously estimated gene trees, as in STEM, uses those trees as the observations. Under the full sequence likelihood, they are latent variables. [Kubatko, Carstens and Knowles (2009), “Methods”](https://doi.org/10.1093/bioinformatics/btp079).

Maddison posed the question. The cited authors developed the methods and reported the experiments. Codex checked the match to the question and prepared this record.
