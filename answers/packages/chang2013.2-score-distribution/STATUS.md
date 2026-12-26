# Status and source audit

Question `chang2013.2` is **Partial**. The finite duplication–loss result passed pinned Lean and NanoDa verification.

## Established in this package

The complete finite joint duplication/loss histogram for any fixed rooted binary multicopy gene forest, over all rooted binary species trees on an arbitrary finite species set. This includes missing taxa with family birth at the observed gene-root LCA, terminal duplications, exact count multiplicities, and an executable conditional unranking algorithm.

The proof is a generating-function extension of known subset dynamic programming. Its model bridge derives the score from literal LCA addresses. In particular, neither the desired LCA decomposition nor the full tree family is assumed in a hypothesis.

## Primary sources checked

| Source | Finding / use |
| --- | --- |
| [Chang, Górecki, Eulenstein (2013)](https://doi.org/10.1142/S0219720013420055), [indexed author abstract](https://pubmed.ncbi.nlm.nih.gov/24131054/) | The publisher PDF confirms the outlook on distributions in §5, p. 1342005-13. Sections 2–3 cover duplication, loss, deep coalescence and Robinson–Foulds costs. For missing taxa, the minus method on p. 1342005-9 contracts the host to each family’s taxa. The present result keeps the host unpruned. |
| [Rusin, Lyubetskaya, Gorbunov, Lyubetsky (2014)](https://doi.org/10.1155/2014/642089), [author article](https://pmc.ncbi.nlm.nih.gov/articles/PMC3985182/) | Established species-tree and reconciliation dynamic-programming background, with explicit distinctions among loss models. No novelty claim for subset optimization. |
| [Górecki, Markin, Mykowiecka, Paszek, Eulenstein (ISBRA 2017)](https://markin-alex.github.io/documents/papers/meandls.pdf) | Closed means of duplication, loss and combined costs for fixed bijectively labeled gene trees under uniform species trees. Figures 3–4 chart normalized empirical quantities and the distribution of those means across gene-tree shapes. |
| [Górecki–Tiuryn, Inferring phylogeny from whole genomes](https://doi.org/10.1093/bioinformatics/btl296) | LCA duplication and loss scoring, including comparable versus incomparable child mappings. |
| [Zheng–Zhang (2014)](https://doi.org/10.1089/cmb.2014.0021), [article](https://pmc.ncbi.nlm.nih.gov/articles/PMC4116105/) | Cost terraces and open asymptotic-distribution questions. This package computes exact finite distributions and does not settle their proposed normal limits. |

Searches screened score distributions, generating functions, reconciliation partition functions, and fixed-gene-tree mean formulas. Partition-function work on reconciliations within a **fixed** species tree or on gene-adjacency histories does not establish this histogram over **varying** species-tree topologies. A literature search cannot certify priority; specialist review remains pending.

## Older route excluded: `eulenstein1998.1`

[Ma, Li and Zhang, *From Gene Trees to Species Trees* (SIAM J. Comput. 30, 2000, 729–752)](https://doi.org/10.1137/S0097539798343362) explicitly states in its abstract that its linear-time algorithm computes losses in duplications associated with the LCA mapping. The abstract then says: “This answers a problem raised recently by Eulenstein, Mirkin, and Vingron”. [The authors' institutional record](https://scholars.cityu.edu.hk/en/publications/from-gene-trees-to-species-trees/) gives the same description.

That is direct evidence against treating the catalogue's `eulenstein1998.1` loss-attribution question as unanswered. No new-proof package or novelty claim was prepared for it. The exact meaning of “linear time” versus expanded output should be checked in the full algorithm before quoting a detailed complexity guarantee; the source's explicit resolution claim suffices to exclude it from this research batch.

For `eulenstein1998.2`, the original abstract gives loss = crossings + duplications and loss = intermediates + one-sided duplications. Combined with known loss/duplication and RF comparisons, this suggested an immediate bound-transfer route rather than a substantial new result. It was parked, not marked solved here.

## Existing repository work excluded

PR #28 / `chang2013.1-maximization-hardness` addresses maximization hardness for duplication and RF. It neither computes the joint duplication/loss histogram nor supplies this local loss decomposition. GDL PRs #21, #40, and #45 were checked for overlap; their fixed-tree reconciliation counts, loss inference, near-optimum enumeration, and labeled-distance results concern different outputs.

## Remaining work

1. Review historical novelty and compare practical runtime against species-tree enumeration and Chang's optimization implementation.
2. Develop asymptotic laws or stronger output complexity bounds, and extend to other loss conventions and event models where an exact unambiguous local decomposition exists.
3. Formally verify the dictionary convolution, rank/unrank implementation, random integer sampling, and resource bounds if these are to enter the Lean claim.

All 14 original targets passed the pinned build and sandboxed Comparator
with Lean and NanoDa. The enforcing audit checked 286 declarations. The finite
enumeration uses canonical recursive species trees, and the manuscript gives
the correspondence with conventional non-plane trees.
