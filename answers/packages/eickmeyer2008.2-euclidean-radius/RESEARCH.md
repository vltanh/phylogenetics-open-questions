# Selection and research record

The source question is `eickmeyer2008.2` (2008): compute the Euclidean safety radius of neighbor joining beyond five taxa. The main branch and all fetched remote branch trees had no directory for this question; GitHub PR search returned no Eickmeyer/Haws/Fiorini work. The closely related topology-wise history count is already covered by `origin/research/statistics-reconstruction-20261129/davidson2020.1-agglomeration-counts` and was excluded.

The chosen result is an exact six-taxon radius, distinguished by the two tree shapes, plus a correction of the five-taxon value under the source's stated pair-coordinate convention. The proof uses seven explicit first-selection certificates and the final-quartet normal, not numerical optimization as a premise.

Parallel routes parked:

* `fiorini2012.1`: all labelled binary trees through nine taxa agree with the cycle conjecture (optima for n=3,...,9: 3, 5, 27/4, 9, 11, 53/4, 245/16 in the source's doubled normalization). An unrestricted lower bound was not obtained. The 2026 Catanzaro–Pesenti–Pisanu approximability note does not settle the cycle conjecture. No new theorem is claimed.
* `haws2011.1`: sampled TBR-related pairs among all 10,395 eight-taxon trees passed an adjacency LP; this is numerical reconnaissance and proves no unrestricted adjacency statement. No counterexample or proof was obtained.
* The natural hook-length approach to NJ agglomeration counts was excluded after finding the existing package above.

## Literature checked

* Eickmeyer, Huggins, Pachter and Yoshida (2008), doi:10.1186/1748-7188-3-5, Section 4, Equation (4), Theorem 4.2 and the question immediately following it. The paper uses one coordinate per unordered pair, sets alpha+beta=1, then divides the distance by min(alpha,beta). Its printed distance is beta/sqrt(3). Direct substitution into its own NJ reduction gives 2 beta/sqrt(3).
* Davidson and Martín del Campo (2020), doi:10.3389/fgene.2020.584785, explains histories and the final complementary-pair tie. This package retains both final choices, so its exhaustive list has 60 five-taxon and 900 six-taxon traces.
* Mihaescu, Levy and Pachter (2009), Why Neighbor-Joining Works: classical robustness background. No claim to improving its infinity-norm results is made.

Targeted primary-source searches for a later Euclidean-radius calculation did not locate one. Novelty is provisional pending specialist review. The original authors have not been contacted.
