# Prior-work screening and scope

- Jens Gramm, *Fixed-Parameter Algorithms for the Consensus Analysis of Genomic Data*
  (doctoral thesis, 2003), [PDF](https://d-nb.info/973911271/34), §7.1 defines signed
  orderings and breakpoint distance with end markers, §7.5, p. 135, Q3 asks whether
  Breakpoint Center is FPT in the distance parameter. The next sentence asks a
  separate hardness question for k=3, not addressed here.
- Gramm and Niedermeier, *Breakpoint medians and breakpoint phylogenies: a fixed-parameter approach*,
  Bioinformatics 18 (2002), S128–S139, [DOI](https://doi.org/10.1093/bioinformatics/18.suppl_2.S128).
  Median uses a sum, so its parameter is not the radius in Center.
- Cunha, Sau and Souza, *On the parameterized complexity of the median and closest
  problems under some permutation metrics*, Algorithms for Molecular Biology 19:24
  (2024), [DOI](https://doi.org/10.1186/s13015-024-00269-z).
  Table 1 and conclusion leave Breakpoint Closest parameterized by d open; their
  Theorem 5.3 gives FPT for other metrics, and Corollary 5.3 gives a conditional
  polynomial-kernel lower bound for their Breakpoint Closest convention.
  Our result concerns FPT, not polynomial kernels, and is compatible with that lower bound.
  Their definition in §2 describes ordered pairs in prose but writes unordered pairs
  in the set formula; the argument here covers both interpretations.
- Searches on November 30, 2026: "breakpoint center" fixed parameter tractable,
  "breakpoint closest" fixed parameter tractable, breakpoint center FPT algorithm,
  breakpoint closest 2025 and 2026. No intervening FPT result located; this is
  bounded negative evidence, not a guarantee of novelty.
- Repository baseline 1c274921c61b55d0fc9e338b1316b51c467b7685: catalogue row was open with
  no linked draft; default-branch code search for gramm2003-consensus.19 returned
  no results, all-state PR searches for the identifier, Breakpoint Center,
  Breakpoint Closest and corresponding hyphenated terms returned none.
  Branch-prefix search for gramm2003-consensus returned a .27 branch, not .19.
  This does not exhaust every unindexed remote branch.
- Older candidates Yule (1925) .2/.3 were excluded because the repository already
  records screening of both (drafts/mckenzie2000.1-cherry-uncertainty/SOURCES.md)
  and a .3 recovery branch exists; related Reed and Hughes (2007) catastrophe
  work must be credited. Gusfield (2004) site consistency has known convex
  bipartite matching algorithms and a matrix-versus-graph input ambiguity.
