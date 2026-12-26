# Primary-source and novelty audit

**Question:** `epik.1`, EPIK: precise and scalable evolutionary placement with informative k-mers, Romashchenko, Linard, Pardi and Rivals, *Bioinformatics* 39(12):btad692 (2023), DOI https://doi.org/10.1093/bioinformatics/btad692. Section 5 states that an algorithm assessing k-mer informativeness during computation would be useful, since their filter currently requires all branch-specific scores.

## Original score formula

EPIK §2.2 defines the *presence-only* information filter as a constant times total word score multiplied by the difference of uniform branch entropy and posterior branch entropy. We implement this exact ranking with natural logs (a positive scale change). EPIK §2.1 defines each branch's word score by maximum over sliding reference windows and the two ghost locations corresponding to that branch. Only branch scores greater than epsilon are stored.

**Source-code-specific correction:** The IPK `mif0_filter::calc_filter_values()` function in `ipk/src/filter.cpp`, source commit [`84b65e92abe67b3bbaf04cca32af41d29f25e224`](https://github.com/phylo42/IPK/blob/84b65e92abe67b3bbaf04cca32af41d29f25e224/ipk/src/filter.cpp), adds `threshold` to the score sum **for every absent branch** and adds the resulting Shannon contribution. The filter computes `score_sum * (HcBw1 - Hc)` and sorts ascending, equal to sorting the positive expression in our paper descending. Zero imputation would change the score and would not be source-faithful. Our code imputes epsilon and checks exact ties.

## Existing methods

- [IPK](https://github.com/phylo42/IPK), `db_builder.cpp`, starts filter stage only after the database-building stage, and `filter.cpp` loops over completed branch entries. Neither inspected stage applies MI upper bounds during word enumeration.
- Generic branch-and-bound, interval branch score bounds, best-first ranked enumeration, KL convexity and log-sum inequalities are established. [Boyd--Vandenberghe, *Convex Optimization*](https://web.stanford.edu/~boyd/cvxbook/) gives standard convexity of relative entropy. We do not claim new general convexity mathematics or a new general ranked-heap algorithm.
- Targeted searches on 30 November 2026 for `phylo-k-mer mutual information branch and bound`, `EPIK informativeness during computation`, `online informative phylo-k-mers`, `early pruning MI EPIK`, and `phylo-k-mer partial score MI upper bound` found the original EPIK method and adjacent standard information-theoretic feature selection, but no directly matching online implementation/theorem. This is not an exhaustive priority/novelty determination.

## Precise contribution and what is not new

The claimed result is the source-compatible combination of (i) exact ghost/window/threshold score intervals for every unfinished word, (ii) MI vertex/grouped upper bounds, (iii) rank-exact best-first and lexicographic DFS filtering, including ties, and (iv) exact rational-log comparison. It is a paper and Python implementation; the method is not integrated into or benchmarked against the C++ IPK source. General convexity, multiway top-K algorithms and scoring equations are prior art.
