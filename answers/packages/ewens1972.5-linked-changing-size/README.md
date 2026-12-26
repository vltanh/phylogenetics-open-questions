# Conditional neutrality tests with linkage and changing population size

Ewens conditions the allele frequencies on sample size $n$ and the observed number $K$ of distinct alleles. In his stationary single-locus neutral model this eliminates the scaled mutation parameter, and the conditional distribution supplies the entropy test. The Discussion asks to account for linkage and changes in population size. [Ewens (1972), Eq. (30), pp. 102–105](https://doi.org/10.1016/0040-5809(72)90035-4)

## Variable size at one locus

Griffiths and Lessard give the full distribution of the number $b_j$ of alleles represented $j$ times under the nonrecombining infinitely-many-alleles coalescent. Equation (4) uses a specified size history and mutation parameter. Restrict this law to $\sum_j b_j=K$ and normalize by the mass of that event. Summing the conditional masses by entropy gives the corresponding null tail. The event-time integral depends on the size history and mutation parameter. [Griffiths and Lessard (2005), §3, Eq. (4), pp. 169–170](https://dms.umontreal.ca/~lessards/GriffithsLessardTPB2005.pdf)

## Recombining haplotypes

Hudson estimates the homozygosity test distribution at a fixed observed allele count in stationary finite-locus recombination models. In Table I, the four-locus model uses samples of 100 gametes. For $K=5$, the estimated conditional mean is 0.488 at $(\theta,R)=(0.5,5)$ and 0.551 at $(2,20)$. In the eight-locus example, 289 of 10,000 simulated samples of 21 chromosomes have the observed $K=10$. None of these replicates reaches the observed extremity. The simulation alone does not give a zero tail probability. [Hudson (1983), §4, Table I and p. 195](https://doi.org/10.1016/0040-5809(83)90013-8)

Innan et al. condition on the observed number $S$ of segregating sites. Procedure 4 samples a recombination genealogy and accepts it with probability proportional to the probability of $S$ on that genealogy. The accepted genealogy supplies the haplotypes after placing $S$ mutations. Under growth, the procedure adjusts the time scale and uses a model-specific point estimate of the mutation parameter. Table 7 gives estimated tail probabilities for the observed data for $n=10$ and $S=55$, using 100,000 accepted genealogies per setting. For example, at recombination parameter $\rho=0.1$ and growth parameter $\beta=1$, the configuration test gives $427\times10^{-5}$. Figures 2–3 report power against specified demographic departures from their chosen nulls. [Innan et al. (2005), Procedure 4, Figures 2–3 and Table 7](https://pmc.ncbi.nlm.nih.gov/articles/PMC1449527/)

## Conditional calibration for a specified joint model

Hudson’s neutral infinite-sites simulator produces phased sequence haplotypes under a specified size history, recombination and mutation rate. Keep independent replicates with the observed $K$, assuming that the conditioning event has positive probability. At a fixed accepted sample count $m$, the observed entropy and simulated entropies are conditionally exchangeable under this null. For a prespecified tail, the rank p-value $(1+b)/(m+1)$ is conservative with ties, where $b$ counts simulations at least as extreme as the observed sample. Fitting the neutral parameters to the observation requires a further calibration argument. [Hudson (2002), pp. 337–338](https://doi.org/10.1093/bioinformatics/18.2.337) and [Phipson and Smyth (2010), §4](https://doi.org/10.2202/1544-6115.1585)

For two linked loci with finite-state mutation and a specified piecewise constant size history, Kamm et al. give exact probabilities for fully specified haplotype counts. Conditioning and summing over count configurations gives an entropy tail for that two-locus model. [Kamm et al. (2016), Theorem 1](https://arxiv.org/abs/1510.06017)

## What conditioning can remove

For a positive constant $c$, normalizing weights $c w(x)$ gives the same law as normalizing $w(x)$. This accounts for the common mutation factor at fixed $K$ in the Ewens law. At $n=4$ and $K=2$, on randomly ordered positive compositions, the relative weights are $1/3,1/4,1/3$. The probability of $(2,2)$ is $3/11$.

The [finite linked model](../ewens1972.5-conditional-calibration/docs/paper.pdf) gives an exact counterexample to general cancellation. It treats a range of neutral parameters through uniform control of the conditional rejection probability. The [Lean proofs](../ewens1972.5-conditional-calibration/README.md) cover conditioning, summation by count profile, inclusive tails, the exchangeable rank bound and the small Ewens calculation. The cited sampling laws and numerical studies are external results.
