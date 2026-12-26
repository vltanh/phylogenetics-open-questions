# Research note for satya2008.1

Satya and Mukherjee define incomplete binary haplotypes and unphased
diploid genotypes in Section 2. Their undirected perfect tree uses one
single-site edge per column, and each observation labels some vertex.
The definition permits unobserved vertices and invariant sample
columns. Section 6.3 asks to extend the problem to imperfect trees.
With the mandatory-mutation convention, an optimum equal to the
number of columns realizes their perfect-tree definition.
[Original formulation](https://doi.org/10.1109/TCBB.2007.70218)

Sridhar et al., Theorem 3 and its Appendix, separate the optimal
completed-data Steiner cost over four-gamete conflict components.
Isolated variable sites contribute one, and constant sites can be
omitted for ordinary parsimony. Section 3.3 recovers multiplicities
of repeated splits by weighting their edges. The incomplete-data
argument places every actual conflict inside a potential component
and glues independently feasible dosage choices along the partition.
[Complete-data decomposition](https://www.cs.cmu.edu/afs/cs.cmu.edu/Web/People/guyb/papers/SLBRRS07.pdf)

Misra et al., Sections 2.2–2.5, give the weighted Buneman theorem used
to obtain each completed component's witnessing tree. Sridhar et al.'s
direct genotype solver works with complete dosage vectors. Its LPL
evaluation uses HAP to infer missing data before optimization.
[Weighted Buneman pruning](https://pmc.ncbi.nlm.nih.gov/articles/PMC3123839/) ·
[Direct genotype parsimony](https://doi.org/10.1186/1471-2105-8-472)
