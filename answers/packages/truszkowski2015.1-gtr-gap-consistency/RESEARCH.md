# Sources and scope

1. Truszkowski and Goldman (2016), **Maximum Likelihood Phylogenetic
   Inference is Consistent on Multiple Sequence Alignments, with or without
   Gaps**, DOI [10.1093/sysbio/syv089](https://doi.org/10.1093/sysbio/syv089).
   Full text:
   [author-version PDF mirror](https://pdfs.semanticscholar.org/9d3f/232d878330df0140d2fc8c06ece4a937aed1.pdf).
   Page 332
   explicitly leaves a joint tree/rate-matrix distance for GTR to future work.
   Assumptions 1–2 on page 330 require divergence of pair coverage and
   nonempty category sizes, not a positive limiting proportion.
2. Chang (1996), **Full reconstruction of Markov models on evolutionary
   trees: identifiability and consistency**, DOI
   [10.1016/S0025-5564(96)00075-2](https://doi.org/10.1016/S0025-5564(96)00075-2).
   [Author-hosted primary paper](https://www.stat.yale.edu/~jtc5/papers/FullRecMathBiosci1996.pdf).
   This is credited as existing nongapped general-Markov theory. It is not
   represented as a new result of this package.
3. Semple and Steel (2003), **Phylogenetics**, particularly tree-based metrics
   and Markov models on trees. [Publisher](https://academic.oup.com/book/53370),
   [tree-metric chapter](https://doi.org/10.1093/oso/9780198509424.003.0008).
   Standard reduced additive-tree uniqueness and stationary tree marginal
   identities are treated as background, with the formal boundary disclosed.
4. Warnow (2012), **Standard maximum likelihood analyses of alignments with
   gaps can be statistically inconsistent**, DOI
   [10.1371/currents.RRN1308](https://doi.org/10.1371/currents.RRN1308).
   Its substitution-free obstruction concerns a different setting. The present model
   has positive pair distances and a normalized irreducible generator.

## Nested alignments

The result uses the true homology alignment and a common stationary reversible model. The almost-sure obstruction concerns coverage assumptions with position-dependent deletions. It does not address a homogeneous indel process or estimated alignments. The deletion clocks act on permanent ancestral indices independently of the base identities. Only finitely many prescribed masks fail almost surely, so the block proof applies conditional on the realized masks. The example addresses the coverage hypotheses on page 330. It makes no claim about a common spatially homogeneous deletion rate.
