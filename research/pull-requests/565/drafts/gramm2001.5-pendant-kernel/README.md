# A sharp pendant-group reduction for minimum quartet inconsistency

**Literature and Claimed for `gramm2001.5`.** The catalogue already notes that low-error reconstruction implies a polynomial kernel. For every fixed positive δ the instance can be reduced to at most max(5, ⌈δk⌉) taxa using Wu, You and Lin’s result. [Original question](https://doi.org/10.1007/3-540-48194-x_23) · [Polynomial reconstruction for fixed linear error budgets](https://doi.org/10.1016/j.ipl.2006.05.013).

Our deletion rule recognizes groups whose internal rooted topology and external quartet behavior can be certified even when the full input is inconsistent. Disjoint groups collapse to an exact weighted quotient with one representative each. Keeping any min(m,k+1) members of a group of size m instead gives an ordinary unweighted quartet instance. The capped optimum and a solution of optimal cost at most k are preserved. An explicit four-outside-taxon input shows that retaining only k representatives can change the answer.

[Draft PDF](docs/paper.pdf) · [Source](docs/paper.tex) · [Prior work](docs/CREDITS.md)

## Implementation

`discover(V,data)` in `checks/modules.py` finds all nontrivial certified groups and their rooted trees. `reduce_once(V,data,k)` applies the first size-decreasing unweighted rule. `quotient(V,data,groups)` builds the weighted table for chosen disjoint groups. The input maps each sorted quartet of distinct integer labels to either side of its two-pair split.

Run `python3 -B checks/verify.py`. Ten group instances matched full enumeration of the optimum. Thirty capped-optimum comparisons, three weighted quotients of disjoint groups, and the sharpness example also passed. The code implements the new rule and exact small-instance oracles. The polynomial oracle for the separate historical cutoff is supplied by the cited algorithm.

## Draft Lean

The ten benchmark statements are uncompiled. Five full geometry or search obligations remain open in the Solution. The other draft proofs cover the kernel decision case split, capped multiplication, products and sums, and the finite sharpness table. No Lean build, axiom audit or kernel replay was performed.

| Paper | Lean statements |
| --- | --- |
| Theorem 1, low-error oracle to kernel | `kernel_correct` |
| Theorem 2, candidate enumeration | `recognition` |
| Theorem 3, exact quotient | `graft_score`, `quotient_value` |
| Theorem 4, unweighted deletion and sharpness | `min_mul_cap`, `cap_product`, `cap_sum`, `deletion`, `sharp_words`, `sharp_threshold` |

[Challenge](lean/palomar/PendantKernel/Challenge.lean) · [Solution](lean/palomar/PendantKernel/Solution.lean) · [Registry metadata](lean/palomar/PendantKernel/formalization.yaml)
