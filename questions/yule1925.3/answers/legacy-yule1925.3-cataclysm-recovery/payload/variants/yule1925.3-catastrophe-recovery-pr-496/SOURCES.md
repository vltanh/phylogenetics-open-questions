# Literature and duplicate audit

Catalogue: questions.tsv at main blob 50a1da98a46b37e1828da75c20c819fc547e8276. The row yule1925.3 is theoretical/open, has no linked draft, and asks for the distribution after renewed evolution. Original PDF pp. 59–60 examined: https://www.uvm.edu/pdodds/research/papers/others/1925/yule1925a.pdf (source DOI 10.1098/rstb.1925.0002).

Repository main README and indexed code searched for yule1925.2, yule1925.3; all-state PR search yule1925 returned no matches. Existing screening was found in drafts/mckenzie2000.1-cherry-uncertainty/SOURCES.md and drafts/choi2020.1-cherry-tv-comparison/SELECTION.md, including archived PR #57 and #313. They explicitly deferred these questions, pointing out that a generic thinning identity and Reed–Hughes are insufficient. We do not claim a first attempt; we extend the existing screening to an exact finite-age recovery law. No prior complete package was found in this bounded search; unindexed branch contents were not exhaustively checked.

Literature queries: Yule 1925 cataclysm genus size subsequent evolution; Yule–Simon binomial thinning zero truncation; finite-time genus distributions, fossil taxa and catastrophe recovery. 
- Reed & Hughes 2007, https://doi.org/10.1186/1742-4682-4-12, eqs. (1), (2), (16)–(19): pioneering and derived genus distributions between cataclysmic extinctions. Their total species process has rate lambda+gamma per species; Yule 1925's generic mutation intensity is gamma per genus, independent of genus size. We credit their related work and do not claim their results anew.
- Reed & Hughes 2002, https://doi.org/10.1006/jtbi.2002.3009: background continuous birth/death and random ages.
- 2025 centenary paper, https://pubmed.ncbi.nlm.nih.gov/39976410/: generalized age-size mixing and random-genus distributions.
- 1925 original, p. 24: per-genus generic mutation assumption; pp. 59–60: independent species survival and subsequent growth; finite-time law Section III.

The standard pgf composition and thinning identities are not novel. The complete original-model expression, finite sequence update and quantitative forgetting bound are the contributions recorded; independent priority review remains necessary. This is not a claim about different genus-formation models or the expectation of a random empirical frequency.
