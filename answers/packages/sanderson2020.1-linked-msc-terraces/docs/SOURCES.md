# Source and overlap screen

Screen date: 29 November 2026. Repository base: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Catalog scope

The `sanderson2020.1` row in the repository's `questions.tsv` is theoretical and asks whether terraces extend to certain model-based species-tree methods. The source discussion is page 17 of Sanderson, McMahon, and Steel (2020). No global question/status table is changed by this package.

## Primary sources read

1. **Sanderson, McMahon, Steel (2020), “Terraces in Gene Tree Reconciliation-Based Species Tree Inference.”** [DOI](https://doi.org/10.1101/2020.04.17.047092); [author PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/terraces.pdf). The discussion motivates model-based extensions; the main framework concerns reconciliation scores.
2. **Habib, Roy, Hasan, Rahman, Bayzid (2024), “Terraces in species tree inference from gene trees.”** [Publisher](https://link.springer.com/article/10.1186/s12862-024-02309-z); [PMC](https://pmc.ncbi.nlm.nih.gov/articles/PMC11533290/). Read Definition 2, the following additive-score definition, Proposition 1 and Corollary 1. The text explicitly lists MP-EST pseudo-likelihood among additive examples. We credit this prior discussion and do not present the bare model-based extension as first established here. The present criterion retains the constraints from shared branch lengths; joint profiling is not generally a topology-only additive objective, as our explicit finite-data example shows.
3. **Liu, Yu, Edwards (2010), “A maximum pseudo-likelihood approach for estimating species trees under the coalescent model.”** [Publisher](https://link.springer.com/article/10.1186/1471-2148-10-302). Background for the rooted-triple MSC law and species-tree coalescent-length pseudolikelihood. The standard triple formula is not claimed as new.
4. **Allman, Degnan, Rhodes (2011), “Identifying the rooted species tree from the distribution of unrooted gene trees under the coalescent.”** [DOI](https://doi.org/10.1007/s00285-010-0355-7); [author PDF](https://www.cs.uaf.edu/~jrhodes/papers/STfromUnrootedGTs.pdf). Proposition 1 and its preceding witness-triple argument identify rooted topology and internal lengths from rooted-triple probabilities. This and MSC sampling consistency supply the explicitly identified background interface for the richer full-locus-law transfer.
5. **Chernomor, von Haeseler, Minh (2016), “Terrace Aware Data Structure for Phylogenomic Inference from Supermatrices.”** [Publisher](https://academic.oup.com/sysbio/article/65/6/997/2281634); [DOI](https://doi.org/10.1093/sysbio/syw037). Read the edge-unlinked, edge-linked proportional, and edge-linked equal partition-model distinction. Shared-parameter dependence is not a new general observation.

## New claim and prior-work boundary

The new claims are the exact shared-length law-family equivalence via binary path-incidence cones; two-sided nonnegative matrix certificates with an explicit strictly positive transport; necessity including invisible columns and the open-domain boundary; complete anchor-cover equality classes and their disjointness; and the exact finite-data separation of shared-length profiles. The tree-to-path bridge is proved from laminar clades, rather than assuming a tree normal form.

General finite-dimensional convexity, rational linear programming, the independent-support reduction for cones, the standard MSC triple law, rooted-triple metric identifiability, sampling consistency, and the existence of topology-based terrace work are background. The reference algorithm performs exact small-instance enumeration and certificate verification; it is not a new LP solver.

The original question is marked **Partial**. This scope choice is deliberate: prior literature already discusses a model-based extension, and unrooted/sequence/Bayesian/variable-population observation families are not settled here.

## Repository overlap check

The coordinating agent refreshed the repository's PR inventory to **257 PRs**, checked the newest 100 and the previously screened older 153 plus subsequent additions, and found no `sanderson2020.1` overlap. The initial current-batch snapshot was `/tmp/branch-support-batch3-pr-index.json` (253 entries); the later refresh supplied the 257-entry result. Main remained the base revision above. The coordinator will recheck immediately before publication.

Queries included variants of “multispecies coalescent terraces likelihood linked branch lengths” and “terraces species tree likelihood cone,” plus forward/background checks around Habib 2024 and MP-EST. No matching exact linked MSC cone criterion was found in this bounded screen. This is a documented search, not a claim of exhaustive novelty certification.
