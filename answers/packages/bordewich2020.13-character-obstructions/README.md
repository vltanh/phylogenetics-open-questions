# Compressing low-state characters in local obstructions to perfect phylogeny

**Result status: Partial.** The size of a minimal incompatible gapless profile of characters with at most $r$ states is at most $\max(3,(2^r-1)p)$, where $p$ characters have at least four states. The compression preserves feasibility against every subfamily of high-state characters. For the interior splice in van Iersel, Jones and Kelk's lobster construction, eight states are necessary and sufficient to reject that splice while displaying the same character on both endpoints.

The compression bound depends on $p$. The question of whether an alphabet-only bound exists for four through seven states remains open. The [Dagstuhl problem](https://doi.org/10.4230/DagRep.9.10.134) and [Van Iersel et al.](https://doi.org/10.1093/sysbio/syz009) pose the same gapless problem.

## Lean coverage

Lean, NanoDa and verified Con-Ron accepted six targets. They cover the exact count of binary factors, safety and retention of factor profiles, extraction preserving all high-state subfamilies, the resulting linear bound, and the eight-state witness for sixteen taxa. The global reduction assumes the published ternary obstruction theorem and the manuscript lemmas on one-character extension and state-tree factorization. The manuscript proves the latter two lemmas and the sharp splice threshold for all interior indices. The running-time analysis is also in the manuscript.

## Reproduction

```sh
python3 -B checks/verify.py
sha256sum -c submission.sha256
sha256sum -c MANIFEST.sha256
(cd lean && lake build)
```

The standalone ZIP includes the manuscript, exact Python checks, and the independent Challenge and Solution for Lean 4.37.0-rc1.
