# Research audit and remaining work

Question: `truszkowski2015.1`.

Date: November 29, 2026 (client date). Status: **Partial**, with the explicit
finite certificate and consistency-in-probability results **Claimed**.

## Repository avoidance

- An all-state GitHub PR search in `vltanh/phylogenetics-open-questions` for
  `truszkowski` returned no matches before work began.
- The current `main` top-level tree was searched for `truszkowski`, `gtr`,
  `gap`, and `indel`; no directory addressed this question.
- Existing indel PRs about fixed-spectrum TKF impossibility, arbitrary-depth
  reconstruction, and Xue parameter fibres were excluded by the coordinator.
  This package does not continue or duplicate those questions.

## Primary sources inspected

1. Truszkowski and Goldman (2016), **Maximum Likelihood Phylogenetic
   Inference is Consistent on Multiple Sequence Alignments, with or without
   Gaps**, DOI [10.1093/sysbio/syv089](https://doi.org/10.1093/sysbio/syv089).
   Full text:
   [author-version PDF mirror](https://pdfs.semanticscholar.org/9d3f/232d878330df0140d2fc8c06ece4a937aed1.pdf).
   The inspected source is six pages, journal pages 328–333. Page 332
   explicitly leaves a joint tree/rate-matrix distance for GTR to future work.
   Assumptions 1–2 on page 330 require divergence of pair coverage and
   nonempty category sizes, not a positive limiting proportion.
2. Chang (1996), **Full reconstruction of Markov models on evolutionary
   trees: identifiability and consistency**, DOI
   [10.1016/S0025-5564(96)00075-2](https://doi.org/10.1016/S0025-5564(96)00075-2).
   [Author-hosted primary paper](https://www.stat.yale.edu/~jtc5/papers/FullRecMathBiosci1996.pdf).
   This is credited as existing nongapped general-Markov theory; it is not
   represented as a new result of this package.
3. Semple and Steel (2003), **Phylogenetics**, particularly tree-based metrics
   and Markov models on trees. [Publisher](https://academic.oup.com/book/53370),
   [tree-metric chapter](https://doi.org/10.1093/oso/9780198509424.003.0008).
   Standard reduced additive-tree uniqueness and stationary tree marginal
   identities are treated as background, with the formal boundary disclosed.
4. Warnow (2012), **Standard maximum likelihood analyses of alignments with
   gaps can be statistically inconsistent**, DOI
   [10.1371/currents.RRN1308](https://doi.org/10.1371/currents.RRN1308).
   Its substitution-free obstruction is not contradicted: the present model
   has positive pair distances and a normalized irreducible generator.

## Search coverage and contribution

Searches included the original title with “GTR”, “general time reversible”,
“joint”, “consistency”, “gapped alignments”, and “rate matrix”; also checked
later indel-review citations and the original authors' future-work statement.
No primary paper was found proving this exact finite mask-coverage bound or
closing the catalogue's joint-model question. This is a targeted search,
not exhaustive priority certification. The scalar information inequalities,
multinomial moments and reversible matrix-log uniqueness are classical.

The proposed contribution is an explicit argument that handles competing
likelihood gains from all mask categories, admits arbitrarily unbalanced
coverage, permits approximate ML, and separates unknown common GTR parameters
through a valid observation-space metric. The formal scripts derive the
finite moment and risk statements from actual categorical sample laws.

## Why the original broad question remains Partial

The source states almost-sure convergence. Its displayed conclusion from
probability bounds establishes convergence in probability; the sum/union
argument also does not explicitly bound gains from the other mask
categories. Our new certificate addresses the latter issue directly and
proves consistency in probability under diverging minimum pair coverage.
We do not infer that the source's final almost-sure conclusion is false.

A possible continuation is a sharp almost-sure theorem under arbitrary
relative category growth, or a counterexample showing a further condition
is needed. A simple method-of-types route gives stronger sufficient growth
conditions but does not settle that minimal hypothesis. It was not added
as an unmatched side theorem. Global likelihood optimization and practical
sample complexity in a growing number of taxa are separate unresolved tasks.
