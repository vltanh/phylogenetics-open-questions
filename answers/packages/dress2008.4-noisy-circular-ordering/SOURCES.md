# Source, selection and remaining-work record

## Selection

The catalogue has 45 theoretical questions in the exact **Alignment quality** family. This package targets only `dress2008.4` (2008). Before selection, local `main` and 113 remote refs were screened for directories matching those IDs, and prior alignment PRs were checked by the coordinating session. No existing directory or prior attempt for this question was found. The 2008 source was read before selecting the theorem. The 2015 Boyce tie-instability question was the reserved fallback and was not worked on in this package.

The partial answer gives a first-stage hardness boundary and an exact TSP
characterization for doubleton columns. General-column algorithms and
downstream tree inference remain outside the package.

## Primary sources checked

1. **Dress et al. (2008), Noisy.** [DOI](https://doi.org/10.1186/1748-7188-3-7), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC2464588/). The “Noise detection using circular orderings” section defines the breakpoint count and uses the strict shuffle tail `ν' > ν`. The algorithm removes `q < cutoff`; Figure 1 instead plots sites with `q > 0.8`. The final Discussion proposes optimizing the circular order before filtering and tree inference. The source's binary run-count formula also specializes to the doubleton histogram proved here.
2. **Garey, Johnson and Tarjan (1976).** [DOI](https://doi.org/10.1137/0205049), [primary-paper PDF](https://www.cs.princeton.edu/courses/archive/spring04/cos423/handouts/the%20planar%20hamiltonian.pdf). The source theorem concerns planar, cubic, triply-connected Hamiltonian circuit. It supplies the complexity premise; this package proves the exact finite alignment reduction.
3. **Papadimitriou and Yannakakis (1993).** [DOI](https://doi.org/10.1287/moor.18.1.1). Established `(1,2)`-TSP context. The draft does not claim a new TSP theorem or transfer multiplicative approximation guarantees through an additive identity.
4. **Held and Karp (1962).** [DOI](https://doi.org/10.1137/0110015), [IBM source record](https://research.ibm.com/publications/a-dynamic-programming-approach-to-sequencing-problems). The implementation uses their established subset-DP idea; machine-cost and implementation-refinement proofs are not formalized.
5. **Expansion of gene clusters, circular orders, and the shortest Hamiltonian path problem (2018).** [DOI](https://doi.org/10.1007/s00285-017-1197-3), [full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC6060901/). Screened as related circular-order work. Its Robinson/Kalmanson genetic-distance setting and evolutionary gene-cluster model differ from optimizing the Noisy shuffle-cutoff objective.

6. **Korostensky and Gonnet (2000).** Their TSP constructs circular orders
   from pairwise PAM distances. The exact Noisy cutoff objective here counts
   retained columns by their shuffled breakpoint scores. [Primary paper](https://doi.org/10.1093/bioinformatics/16.7.619)
7. **Misof et al. (2014).** Their follow-up compares Noisy scores for orders
   from Neighbor-Net, QNet, and a guide tree and studies filtering and
   downstream tree stability. [Primary paper](https://doi.org/10.1186/s13015-014-0022-4)

## Novelty audit

Searches combined Noisy/Dress, circular ordering, randomized sites, Hamiltonian, TSP, and circular consecutive-ones optimization. They found the original program, later applications/reviews, related gene-cluster ordering, and established consecutive-ones/TSP literature. No earlier publication giving this exact Noisy doubleton cutoff calibration and balanced Hamiltonicity encoding was located. This is a targeted search, not exhaustive novelty certification.

The algebra and graph reduction are deliberately simple and their ingredients are classical. The proposed contribution is the exact source-model connection, full cutoff boundary, sparse balanced encoding and arbitrary repeated-site weight identity. Do not present the Hamiltonian hardness premise, finite handshaking lemma, or Held–Karp algorithm as newly discovered.

## Model fidelity and stopped extensions

- Uniform shuffling means uniform placement of the two ones among the `binomial(n,2)` supports. This is the exact population quantity estimated by the source.
- A circular order is its connected spanning simple degree-two graph. Rotation and reversal do not change the score; all graph-to-column and shuffle identities are proved for this representation.
- The weak retention cutoff includes equality. At `n=11`, the positive score equals `4/5`; at `n≥12`, both weak and strict conventions keep exactly adjacent supports.
- Columns in the proved input class have exactly two occurrences of the designated state, with the other state at all remaining taxa. No fixed-size number of taxa or columns is assumed in the theorem.
- A finite-shuffle-bank extension was considered but omitted: a bank fixed in absolute taxon orders and a bank of index permutations applied to each candidate order are different optimization models. The paper avoids an unsupported equivalence between them.
- A stronger theorem about incompatibility of high-scoring retained splits was considered but omitted to keep the fully reviewed package focused. No such theorem is claimed.

## What remains

1. Algorithms and approximation guarantees for arbitrary binary/multistate columns and biologically appropriate losses.
2. A principled coupling or concentration analysis for optimizing a finite-sample shuffle score.
3. Statistical and empirical analysis of the complete two-stage reconstruction procedure.
4. NanoDa and independent human review.

The first-stage reduction is complete within its stated class; these remaining items are not hidden assumptions of that reduction.
