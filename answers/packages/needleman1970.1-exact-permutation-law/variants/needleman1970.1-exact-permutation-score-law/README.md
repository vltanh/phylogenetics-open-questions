# Exact fixed-composition null laws for optimal alignment scores

**Status: Claimed.** The pinned Lean build, local axiom audit and default-kernel Comparator passed all four targets. Question needleman1970.1, Needleman & Wunsch (1970), §3. No asymptotic or unrestricted polynomial-time result is claimed.

The exact histogram/tail count is a memoized sum over (remaining multiplicities, sufficient scoring state), not alignment paths. Double randomization sums exact conditional histograms over distinct first-sequence permutations. For LCS the row has 0/1 increments, hence at most 2^m states; threshold k replaces this by sum_{j=0}^{min(k,m)} binomial(m,j). Full-prefix fallback handles arbitrary deterministic scores without efficiency guarantees. For fixed alphabet the LCS computation is FPT in the shorter length.

## Relation to the main result

The [composition-frontier package](../needleman1970.1-composition-frontiers/) gives the exact one- and two-sided null distributions. This variant adds threshold clipping and its smaller LCS state bound, with separate Lean theorems for a cell and a complete row scan.

## Prior work

Searches of branches, all-state PRs and default-branch code found no direct attempt before the branch was created; searches may miss unindexed work. Booth et al. (2004) give exact binary enumeration under an iid null, the 2005 empirical global-score study and 2006 review discuss simulations or fits, and the density-of-states method counts alignments of a fixed pair rather than optimal scores of shuffled pairs. See paper for references. The dynamic-programming principle is standard; novelty beyond this construction is not asserted, and absence of equivalent prior work is not certified.

## Deliverables

- [Paper source](docs/paper.tex): rebuilt locally from LaTeX.
- [Challenge](lean/palomar/NeedlemanLaw/Challenge.lean) and [Solution](lean/palomar/NeedlemanLaw/Solution.lean): identical definitions and four statements, solution has no intentional placeholders.
- [Comparator configuration](lean/palomar/NeedlemanLaw/comparator.json) and [metadata](lean/palomar/NeedlemanLaw/formalization.yaml).
- [Independent checks](checks/verify.py): python3 checks/verify.py. 465 conditional instances and every threshold checked against all subsequences, plus AABB double-null (36 pairs: 8,22,6 at scores 2,3,4). Signed-score code not independently checked.

Paper Theorems 1,2,3 (cell and scan) correspond to NeedlemanLaw.memo_exact, double_exact, cap_cell, cap_scan. Composition interpretation, standard alignment recurrence, complexity bounds and their applications are manuscript arguments. The local audit reported only standard Lean axioms. NanoDa replay is pending.
