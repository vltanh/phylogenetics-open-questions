# Prior work audit for alon2014.3

## Audit snapshot and selection

The repository audit was performed on **29 November 2026**, with final primary-literature checks on **30 November 2026**.

- Repository: [vltanh/phylogenetics-open-questions](https://github.com/vltanh/phylogenetics-open-questions).
- Main commit: [0960bcc7ac47dc7e28b8be676aaefecac5665507](https://github.com/vltanh/phylogenetics-open-questions/tree/0960bcc7ac47dc7e28b8be676aaefecac5665507).
- Main tree: 7acd66b88894dbae2c76a41afd6e5e9201001243.
- Main tree inventory and relevant existing quartet READMEs were inspected.
- All **286 PR records**, across open and closed states, were searched by question ID, source, mathematical terminology, titles, bodies, and head names.
- All **307 branch names** and sixteen broad branch root inventories were included in the parent audit.

The relevant source question was still listed open without a draft or known-work entry. The question asks which inference rules can act on the small compatible subsets of the globally incompatible Θ(n log n)-quartet constructions, and in particular whether those subsets are fully closed. The original paper's scope is the small subsets of Theorem 6.3; it does not ask whether every larger compatible subfamily has this property.

## Repository exclusions

Search terms included alon2014.3, “fully closed”, “slim”, quartet closure, twofold coverage, and the source authors. No earlier attempt at this question was located.

The existing branches named palomar/alon2014-linear-holes-20261129 and research/alon2014-linear-holes-20261129 concern the distinct sibling question alon2014.4. [PR #198](https://github.com/vltanh/phylogenetics-open-questions/pull/198) for that question was excluded. The existing bonet2012.1 work in [PR #199](https://github.com/vltanh/phylogenetics-open-questions/pull/199), all Dowden questions, and already worked decisive/fixing-taxon problems were likewise excluded from selection.

The reference package fischer2025-perfect.3-fixing-taxon-extremum was used only for directory, toolchain, and Palomar layout. This package does not revisit its problem.

The audit is an evidence record of the searched snapshot. It cannot rule out unpublished work, unindexed papers, deleted private branches, or repository changes after that snapshot.

## Primary literature and conclusions

| Source | Checked result | Consequence for this question |
|---|---|---|
| Alon, Snir, Yuster (2014), *On the compatibility of quartet trees* | Theorem 3.1, Lemma 3.3, the twofold-coverage proof, Theorem 6.3, pp. 1505–1506 | States the open full-closure question. Its construction supplies twofold coverage for all small subfamilies and supports intersecting in at most two taxa. These imply the new positive-excess condition. |
| Grünewald (2012), *Slim sets of binary trees* | Theorem 1.1 | Already proves compatibility whenever every nonempty quartet subfamily S covers at least card(S) + 3 taxa. This is the central published background theorem. It does not itself state the full-closure conclusion in this package. |
| Grünewald, Steel, Swenson (2007), *Closure operations in phylogenetics* | Section 3, Theorem 3.2 | Gives a fixed incompatible six-quartet example on eight taxa with compatible closed proper subsets. This is prior existence evidence, not the asymptotic ASY conclusion. |
| Luo (2024), *Phylogenetic Constraint Satisfaction Problems: Satisfiability, Approximation, and Local-Global Tradeoffs* | Chapter 4, Theorem 4.1.1 and Lemma 4.1.10 | Generalizes the local-global satisfiability construction. For arity four its local scale is n/log n. It neither states full closure nor the n/√log n companion bound. |

The published slim theorem supplies the compatibility step after adjoining one quartet on an absent support. The contribution claimed here is the full-closure deduction from positive excess, its hereditary and bounded-inference consequences, and its application to ASY's explicitly posed question. The paper does not claim slim compatibility as new.

No located source already states the full answer to alon2014.3. This is a qualified search conclusion, not a guarantee of priority. The adjacent fixed-size closed example and the later local-global thesis are cited so that a reviewer can assess the closest prior results.

## Primary links and precise locations

1. **Alon–Snir–Yuster (2014).** [DOI](https://doi.org/10.1137/130941043); [author-hosted final PDF](https://math.haifa.ac.il/raphy/papers/sub-compat.pdf).
   - Lemma 3.3: random global score bound.
   - Definitions 3.4 and 3.7; Lemmas 3.8 and 3.11: support union and twofold coverage.
   - Theorem 6.3 and following question, pp. 1505–1506: small-subset 2-closedness and full closure.
   - Its citation of the earlier slim theorem is acknowledged; the new step is the one-quartet extension argument.
2. **Grünewald (2012).** [DOI](https://doi.org/10.1016/j.jcta.2011.09.007); [arXiv:1006.5280](https://arxiv.org/abs/1006.5280); [indexed manuscript](https://citeseerx.ist.psu.edu/document?doi=8434596a22670746fe7c174b028611f94be7b6b6&repid=rep1&type=pdf).
   - Theorem 1.1 proves slim compatibility.
   - For quartets each tree contributes one interior edge; nonnegative excess becomes the support inequality used here.
   - The direct indexed-PDF endpoint denied one retrieval, but primary indexed theorem text, the arXiv record, and independent source checking supported the exact statement.
3. **Grünewald–Steel–Swenson (2007).** [DOI](https://doi.org/10.1016/j.mbs.2006.11.005); [author-hosted final PDF](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/closure4.pdf); [institutional manuscript](https://ir.canterbury.ac.nz/server/api/core/bitstreams/1727baf3-359e-4c52-8b3e-df6b8070d1a7/content).
   - Theorem 3.2 is the incompatible six-quartet strongly closed example.
4. **Luo (2024).** [UC Santa Cruz thesis record](https://escholarship.org/uc/item/5k55d846); [full thesis PDF](https://escholarship.org/content/qt5k55d846/qt5k55d846_noSplash_0120c6b980cf98d02e3130643040ae04.pdf).
   - Printed pp. 30–35, Chapter 4.1: local-global tradeoffs and twofold coverage.
   - Theorem 4.1.1 has local size n/(log n)^(2/(r−2)); putting r = 4 gives n/log n.

## Web query families

The search used both ordinary and stronger-coverage search passes, with phrases including “quartet fully closed Alon”, “quartet closure twofold”, “quartet closure slim”, “quartet closure positive excess”, “quartet closure sqrt log”, and “quartet closed n log n”. Citations from the original paper were followed to primary sources, and the 2024 thesis was checked after it appeared in the later local-global search.

The result was chosen over newer or already worked questions because it is a long-standing explicit question with a short, general structural deduction and a direct barrier for all bounded-premise inference rules. The companion probability improvement was retained separately to preserve throughput and exact main-paper/Lean scope.
