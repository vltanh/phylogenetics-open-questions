# Source and scope

## Willson's question

[Stephen J. Willson, Reconstruction of certain phylogenetic networks from the genomes at their leaves](https://doi.org/10.1016/j.jtbi.2008.02.015), *Journal of Theoretical Biology* 252(2), 338–349 (2008).

* Section 5, p. 349 asks for a model incorporating homoplasy at normal vertices. The answer is an explicit model of unknown exceptional columns with bounded parallel gains and reversals. The conclusion is exact recovery on the stated domain.
* Section 2, pp. 339–340 defines the observed base set, normal paths and Simple Homoplasy. The base set includes the root, every leaf and every unary vertex. It may include other internal vertices. The clean-column predicate uses one optional distinguished origin per site, the normal inheritance rule and the hybrid rules. In particular the hybrid must inherit a parent's own origins. This last restriction is important for private-site detection.
* Section 3, p. 341 states fixed-network reconstruction. The direct proof in [Origins](lean/SparseHomoplasy/Origins.lean) compares the locations of an origin by their normal sample witnesses. This works without a marker promise.
* Section 4, pp. 343–344 states the topology assumptions and Theorem 4.1. The proof on p. 348 deletes terminals and separates positive hybrids. In particular (A6b3) allows a sampled sibling with a normal child. After deletion of that child the sibling can have only a hybrid child. [Cycle](lean/SparseHomoplasy/Cycle.lean) exhibits distinct graphs with identical clean observations meeting the sampled sibling requirement, the base conditions, the origin and parental-loss requirements and an explicit level assignment.
* Page 340 defines a pseudocycle by a sequence with cyclic indexing. If repetitions are unrestricted, a walk from one parent through the hybrid to the other parent and back through the same hybrid qualifies. [Time](lean/SparseHomoplasy/Time.lean) verifies this and proves that the clock rules force any such closed walk to repeat a hybrid. Thus the clean ambiguity applies to the temporal interpretation and to the exclusion of simple pseudocycles. It does not contradict a condition that forbids every repeated-vertex walk.
* The direct proof uses clock and branching conditions. Whenever a grandparent is still inactive, all its normal children are still live. If it is a grandparent of a hybrid, the two other normal branches exclude a spurious pair signal. This is the structural condition used by [Pair](lean/SparseHomoplasy/Pair.lean).

## Related problems

[Satya, Mukherjee, Alexe, Parida and Bhanot, Constructing near-perfect phylogenies with multiple homoplasy events](https://doi.org/10.1093/bioinformatics/btl262), *Bioinformatics* 22(14), e514–e522 (2006), §2. This work addresses low-homoplasy phylogenies of biallelic haplotypes on trees. The present recovery criterion concerns all explanations under site budgets and includes sampled internal vertices and hybrids.

[López Sánchez and Lafond, Predicting horizontal gene transfers with perfect transfer networks](https://doi.org/10.1186/s13015-023-00242-2), *Algorithms for Molecular Biology* 19, article 6 (2024). Perfect transfer networks use persistence on support arcs and a unique birth for each character. Recognition asks whether a network explains the observations. Here permitted normal changes include losses, and the observations must determine the graph and all realized states on the promised domain.

The [Markov topology model](https://github.com/vltanh/phylogenetics-open-questions/pull/1751) concerns ordered-site distributions. The sparse model uses finite character columns and deterministic worst-case budgets. The [bounded-homoplasy haplotyping problem](https://github.com/vltanh/phylogenetics-open-questions/tree/main/answers/packages/gusfield2002.1-bounded-homoplasy) concerns unphased diploid genotypes.
