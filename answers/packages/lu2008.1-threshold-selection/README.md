# Adaptive selection of intermediate sequences by local-alignment identity

Partial answer to `lu2008.1`. ISPAlign proposes adding intermediate sequences until the distance from every unselected candidate to the current set is strictly below a threshold. The selection distance is one minus the identity reported for an optimal local SSEARCH alignment. The candidate pool comes from an earlier E-value eligibility test and CD-HIT filter. [Lu and Sze, 2008, Sections 3, 6, and 8](https://doi.org/10.1089/cmb.2007.0132)

A priority queue delays pair-alignment scores and returns the same threshold-limited greedy order with the same tie convention. In the score-oracle model the sharp worst-case count of additional pair queries is `k(m-k) + choose(k,2)` for a pool of size `m` and output of size `k`. There are families with larger savings and small cases where eager updating is cheaper. The count excludes seed initialization and applies to the unmetricized score.

A separate greedy set-cover method approximates the minimum number of added candidates meeting the same threshold. A symbolic BLOSUM50/62 witness shows that the triangle inequality can fail and that the farthest-first traversal can use more additions than needed. The witness concerns stage 3 selection on a supplied pool, with pair identities below the stated CD-HIT global cutoff. It does not establish eligibility under the earlier search and masking stages. The count law as a function of input size and downstream alignment accuracy remain open.

## Reproduce

```sh
python -B checks/verify.py
```

- [Manuscript TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Reference and priority-queue threshold selectors and cardinality heuristic](code/pool.py)
- [Pinned Lean source](lean/) and [Palomar metadata](lean/palomar/ThresholdPool/)
- [Standalone source archive](submission.zip) and [checksum](SHA256SUMS)

Lean proves that adding pivots cannot increase the nearest distance, that an exact top key is a valid maximizer including ties, and that the strict stopping condition on unchosen candidates is equivalent to coverage. The order, stopping and query theorems for the full schedule contain proof placeholders. The paper treats concrete heap costs, alignment witnesses and the set-cover approximation.
