# Using a species tree to choose gene-tree topologies

## Page and Charleston’s question

In their lactate dehydrogenase example, Page and Charleston consider whether a gene tree with a slightly worse parsimony score for the sequences may fit the accepted species tree better. They point to Goodman et al., who proposed minimizing the sum of nucleotide replacements, gene duplications and gene expression events. Their expression term includes losses and regulatory activation or inactivation. The 1997 discussion asks for species-tree information to influence the choice of gene tree and notes the difficulty of weighting the events. [Page and Charleston (1997), “Gene Trees from Species Trees,” pp. 238–239](https://best.phylolab.net/papers/1997Page_Charleston.pdf#page=8), [Goodman et al. (1979), p. 132](https://doi.org/10.1093/sysbio/28.2.132).

## Reconciliation parsimony subject to sequence fit

TreeFix takes an alignment, a supplied species topology and an initial gene tree, typically obtained by maximum likelihood from the alignment. For each candidate it evaluates the minimum duplication–loss cost, which by default counts one unit per duplication or loss. It considers alternative gene topologies via nearest-neighbor interchange and subtree prune and regraft, and also considers rerootings. The candidate must meet the sequence-fit requirement $p\ge\alpha$ for a chosen significance level $\alpha$. The default is the Shimodaira–Hasegawa test against the initial gene tree. Among eligible candidates the procedure prefers lower duplication–loss cost and breaks cost ties by sequence likelihood. The method searches a subset of topologies. Figure 1B shows a case in which the cost improves and the selected topology changes, while the true topology in that simulation has a higher duplication–loss cost. [Wu et al. (2013), Fig. 1 and Algorithm, pp. 112–113](https://doi.org/10.1093/sysbio/sys076).

## Direct inference from an alignment

SPIMAP starts from gene sequence alignments and a supplied dated species tree. Its Eq. (5) scores a gene topology $T$, branch lengths $\ell$ and reconciliation $R$ by the product of the sequence likelihood, a branch-length prior and a duplication–loss topology prior. This prior depends on parameters of a birth–death model for duplication and loss along species-tree branches. The rates can be estimated from copy counts across gene families, giving a model-based choice of relative event effects. SPIMAP’s own topology search starts from a neighbor-joining tree built for the alignment and uses the reconciliation prior to guide proposals. [Rasmussen and Kellis (2011), Eq. (5), Rapid Tree Search, and Estimating DL Rate Parameters, pp. 277 and 281–282](https://doi.org/10.1093/molbev/msq189).

GeneRax likewise starts from alignments and a supplied rooted species tree. It searches topologies and branch lengths with a product of sequence and reconciliation likelihoods. Its reconciliation model also includes horizontal transfer. These implementations use the reconciliation of each proposed tree to help select that tree. [Morel et al. (2020), Eq. (12), Fig. 3 and “Joint Likelihood Optimization”](https://doi.org/10.1093/molbev/msaa141).

Page and Charleston posed the question and cited the early parsimony work. The methods are due to their cited authors. Codex checked the source match and prepared this record.
