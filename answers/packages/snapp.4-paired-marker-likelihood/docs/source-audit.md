# Source conventions and scope

[Bryant et al. (2012)](https://doi.org/10.1093/molbev/mss086), Discussion, p. 1930, suggest incorporating linkage using the coalescent with recombination. The [article](https://rosenberglab.stanford.edu/papers/BryantEtAl2012-MolBiolEvol.pdf) defines forward red-to-green and green-to-red mutation rates $u$ and $v$. Use $0$ for red and $1$ for green. A recorded red count $k$ in a sample of size $m$ becomes a green total $m-k$. Ordered sample probabilities are summed over the entire compatible fibre, including all labellings and phases.

The catalogue question concerns the likelihood model. For a rooted species tree with no migration, replace the independent marker product by the joint block score. All sites may belong to one finite ordered block. Each branch uses a positive coalescence rate per unordered pair and nonnegative recombination rates per breakpoint on each chromosome. In diploid generation units $c=1/(2N_e)$. Branch time and rates must use compatible units. Recombination across gaps includes all breakpoints that produce the same cut. Disjoint ancestral material may merge. The stationary weights are shared across populations, while the formal model allows population-specific mutation speeds.

The [single-marker comparison](../checks/verify_numerics.py) evaluates the red-count matrix exponential and hypergeometric split of Bryant et al. independently of the block generator. The ancestral rate is $c=2/\theta$ in mutation units and the stationary red frequency is $v/(u+v)$. The comparison uses a species tree with unequal branch coalescence rates and checks each possible readout against the interval returned by the block calculation.

## Related calculations

* [Griffiths, Jenkins and Song (2008)](https://doi.org/10.1239/aap/1214950213) study importance sampling for linked loci under population subdivision. [Bhaskar and Song (2012)](https://doi.org/10.1239/aap/1339878717) describe partially specified multilocus haplotypes and the sampling recursion used in large-recombination asymptotics.
* [Kamm et al. (2016)](https://doi.org/10.1534/genetics.115.184820) give two-locus probabilities with variable population size. [Slatkin and Pollack (2006)](https://doi.org/10.1534/genetics.105.049593) study linked gene-tree concordance on a species tree.
* [Simonsen and Churchill (1997)](https://doi.org/10.1006/tpbi.1997.1307) analyze the joint genealogy of a pair of chromosomes. The displayed moment system uses per-chromosome cut rate $r$ and pair rate $c$. A site agreement indicator under symmetric mutation with per-lineage flip rate $u$ uses the discount $4u$.

The mathematical claim concerns the finite block likelihood given these models. The small-instance program demonstrates species tree scoring and a discrete posterior. It does not address native software integration, overlapping composite likelihoods, missingness driven by the data, or accuracy on genome-scale inputs.
