# Literature and novelty audit

Audit date: 29 November 2026. This records primary sources consulted, not a
guarantee that no related result exists.

| Source | What is already established | Relation to this package |
|---|---|---|
| Górecki and Eulenstein, 2012, [author PDF](https://bioputer.mimuw.edu.pl/gorecki/urc/dc.pdf), [DOI](https://doi.org/10.1007/978-3-642-32241-9_45) | Linear-time optimal and all-root DC scores for an unrooted gene tree and a rooted species tree; the both-unrooted extension is explicitly left in §4. | Target question. Repeating it over species roots gives a known quadratic baseline, not a new solution. |
| Yu, Warnow, and Nakhleh, 2011, [author PDF](https://www.cs.utexas.edu/~tandy/YuWarnowNakhleh-JCB.pdf), [DOI](https://doi.org/10.1089/cmb.2011.0174) | Lemma 4 and Theorem 2 give simultaneous attainment of maximal-clade minima for a rooted species tree. | Background theorem, reproved in the Lean library. It is not claimed as novel. |
| Górecki, Eulenstein, and Tiuryn, 2013, [PubMed](https://pubmed.ncbi.nlm.nih.gov/23929875/), [DOI](https://doi.org/10.1109/TCBB.2013.22) | Unified linear-time unrooted-gene versus rooted-species reconciliation framework. | The abstract explicitly keeps the comparison species tree rooted; it does not close the present target. |
| Górecki and Eulenstein, 2014, [primary article](https://link.springer.com/article/10.1186/1471-2105-15-S13-S3) | Binary refinement of discordant nonbinary/unrooted genes against rooted species trees. | Different extension. |
| *Exact median-tree inference for unrooted reconciliation costs*, 2020, [primary article](https://pmc.ncbi.nlm.nih.gov/articles/PMC7593691/), [DOI](https://doi.org/10.1186/s12862-020-01700-w) | Median inference of rooted species trees from unrooted gene trees; DC defined through the minimum over gene rootings. | Does not give the fixed-both-unrooted all-species-root hull algorithm considered here. |
| Brejová and Královič, 2020, [primary article](https://www.mdpi.com/1999-4893/13/9/225), [DOI](https://doi.org/10.3390/a13090225) | Linear-time both-unrooted **isometric** reconciliation with given exact branch lengths. | A genuinely both-unrooted result, but a different objective and data model. |
| Tiuryn, Rutecka, and Górecki, 2024, [primary article](https://link.springer.com/article/10.1007/s10878-024-01181-3) | Network-assisted gene rooting under duplication/loss criteria. | Different root information and objective. |

The candidate contribution here is the complementary-gene-hull representation,
its exact joint-root reduction, and an all-side `O(n log n)` implementation.
The searches did not identify a prior publication of this combination. This is
a provisional novelty assessment requiring conventional literature review.

The paper distinguishes the established lineage-count definition and known
simultaneous-attainment background from the new candidate reduction. The Lean
proof does not assume the latter background result: it reconstructs it using
literal root rotations and two-color LCA conditions.

The original linear-time request is not declared solved. Missing taxa and
multifurcations also remain outside the main theorem. No source author has been
contacted, and no endorsement or human review is claimed.
