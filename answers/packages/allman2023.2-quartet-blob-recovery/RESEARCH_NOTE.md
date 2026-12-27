# Scope of allman2023.2

[Allman, Baños, Mitchell and Rhodes](https://doi.org/10.1007/s00285-022-01838-9) ask in Section 1, pp. 3–4, how to infer structure inside a blob beyond small taxon sets and level one. The [paper](docs/paper.pdf) gives a method and inference limits for binary outer-labeled planar galled bloblets at arbitrary level. The broader program includes networks without these structural conditions, estimated gene trees and empirical validation.

## Exact information

Represent the blob with one labeled leaf at each attachment. A switching chooses one parent per hybrid. The data record which resolved quartet trees occur in restrictions of the resulting unrooted trees. Theorem 5 reads the circular adjacencies from the missing resolutions of double rows. A quartet on four boundary labels then reads any circular split. Theorem 8 turns this support into a minimum-hybrid representative by triangulating a polygon with optional vertices between copies of hybrid leaves. A bounded set of split keys at each interval boundary suffices to account for all possible duplicates.

[Holtgrefe et al.](https://doi.org/10.1007/s11538-025-01549-4) define the class in Definitions 2.1–2.4. At level at most two their Proposition 5.4 and Theorem 5.5 identify quartet equivalence with equality of canonical mixed graphs. The specialized cycle and theta searches in Section 5 permit a prescribed low level. The general search requires neither a prescribed level nor any assumption of canonical-form uniqueness beyond those published cases.

Theorem 11 shows exponential ambiguity of hybrid assignments for arbitrary $n$. Even the unrooted displayed trees with their topology probabilities under independent displayed-tree sampling can agree for bloblets ranging from strict level one to strict level $n$. A minimum count is informative about the support class but cannot determine the historical number of hybridizations.

## Statistical information

[Rhodes et al.](https://doi.org/10.1016/j.aam.2024.102804) establish circular-order identifiability in Theorem 5.3. Proposition 6.5 characterizes displayed resolutions as the entries strictly above the population concordance-factor minimum under DT, NMSCcom, and NMSCind with NoAnomQ. Proposition 7.5 gives exact population collisions under its own model assumptions.

For a fixed population with the stated correspondence, the count rule in Section 7 is pointwise consistent from resolved gene-tree samples. Theorem 13 bounds the probability of any support error under the stated gap and locus assumptions. It allows arbitrary dependence among quartet rows at a locus. Proposition 14 gives a finite-sample obstruction to uniform consistency when a hybrid parent can be selected arbitrarily rarely. The [DT simulation](checks/sampling.json) illustrates that exact compatibility after thresholding can coexist with erroneous support.

Section 8 quantifies the displayed-tree limit when each supported resolution has probability at least $δ$. The uniform sample size for support recovery at error $α$ is $(\log(n/α)+O(1))/(-\log(1-δ))$ for $0<δ≤1/3$ and $0<α≤1/2$. The lower bound applies to full displayed-tree samples even if the hybrid leaves and inheritance probabilities are given. Quartet counts suffice for the upper bound.

[Allman et al.](https://doi.org/10.1007/s11538-025-01545-8) derive stronger topology conclusions under specific galled tree-child and sampling assumptions in Theorem 5.7. [Holtgrefe et al.](https://arxiv.org/abs/2610.07855) use quinnets, the induced subnetworks on five leaves. Observing those subnetworks provides information beyond displayed quartet sets.
