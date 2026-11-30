# Literature audit and attribution

**Question:** `moulton2024.2`. **Audit date:** 29 November 2026 (America/Chicago). **Status:** Claimed for the construction and characterization in this directory; no general novelty or priority certification.

## What the primary source already contains

[Moulton, Spillner and Wicke (2024)](https://doi.org/10.1007/s11538-024-01332-x), *Phylogenetic Diversity Indices from an Affine and Projective Viewpoint*, was read in full publisher HTML at the relevant sections:

| Source location | Existing result or definition |
| --- | --- |
| Section 2, equations (5) and property (C) | Linear indices have coefficient matrices; completeness is row sum one. Signed coefficients are allowed. |
| Section 5, equations (13)–(16), Theorem 5.1 | Cluster/split framework and the Fair Proportion–Shapley relationship with unequal side allocations. |
| Section 6, equation (17), Theorem 6.1 | The half-lift preserves completeness. The text also expressly permits unequal positive side allocations. |
| Section 7, formulas following equation (22), Lemma 7.1 | Generalized Pauplin indices from actual cut-matrix right inverses. |
| Section 8, second paragraph | The requested direction from split indices to cluster indices. |

We do not claim the forward lift, unequal allocation, completeness framework, or Fair Proportion–Shapley relationship as new.

## Classical mathematics credited

For a nonnegative row of mass one, restriction to a side followed by division by its positive mass is ordinary finite conditional probability. Its reconstruction identity is the law of total probability. At mass zero, ordinary conditional probability does not determine a conditional row; our uniform choice is an explicit convention in the free fiber.

An accessible primary teaching source is MIT OpenCourseWare, *6.041SC Probabilistic Systems Analysis and Applied Probability* (Fall 2013), [Lecture 3 transcript, page 1](https://ocw.mit.edu/courses/6-041sc-probabilistic-systems-analysis-and-applied-probability-fall-2013/c2a6594729d8e38c021e578b53b3f62c_MIT6_041SCF13_lec03_300k.pdf). It states the conditioning rule, its zero-denominator limitation, and the total-probability decomposition. These facts are classical and are not research novelty claims here.

The source paper cites Dress et al., *Basic Phylogenetic Combinatorics* (2012), Section 9.3, for the combinatorial affine/projective background. The [publisher's front matter](https://assets.cambridge.org/97805217/68320/frontmatter/9780521768320_frontmatter.pdf) and [publisher catalogue](https://www.cambridge.org/core/books/basic-phylogenetic-combinatorics/D2477E14E5C24973BF11BA8049BF9828) were checked. We do not claim to have read that chapter in full, or attribute a diversity-index reverse theorem to it.

## Searches and outcome

Both available web-search engines were used. Searches included the exact source title and author names, and the following phrases and combinations:

- `phylogenetic diversity split cluster reverse Moulton`;
- `split-based cluster-based conditioning indices`;
- `phylogenetic diversity indices disintegration`;
- `phylogenetic diversity side mass split`;
- `phylogenetic diversity indices reverse construction`;
- author/topic queries with 2025 and 2026 in the coordinating agent's search.

The searches located the source article, its author-hosted/preprint versions, and general background. No retrieved primary source stated the complete reverse-construction characterization presented here. That outcome is a bounded search result, not proof that the elementary algebra or its application has never appeared elsewhere. Source authors were not contacted. Repository overlap is recorded separately in [REPOSITORY_AUDIT.md](REPOSITORY_AUDIT.md).

## Precise contribution being claimed

The manuscript supplies an explicit construction on the associated split of each proper cluster and records its complete algebraic behavior: forced side mass, unique nonzero-mass rows, all zero-mass choices, the exact signed obstruction, the range of the fixed half-lift, a complete signed affine alternative with retained-mass reconstruction, and an impossibility of preserving positivity through a midpoint-preserving extension of the exact half-inverse. It also proves the side-mass identity for the published generalized Pauplin formula and obtains its exact local inverse for every right inverse, whether coefficients are signed or nonnegative.

The claimed resolution is the requested construction and these precise limits. The elementary conditioning operation itself is already known. The package does not assert that all possible reverse transformations have been classified, or that every research direction suggested by the original discussion has been exhausted.
