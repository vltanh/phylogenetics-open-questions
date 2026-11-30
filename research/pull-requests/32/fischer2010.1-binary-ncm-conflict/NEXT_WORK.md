# Remaining work

## Established in the current draft

- `fischer2010.1`: strict binary MP–ML conflict exists in the original bounded NCM model. The five-taxon witness has a unique MP tree among all 26 resolved/unresolved topologies.
- For every `0 < u < 1 − 1/√2`, a finite alignment in the explicit `3N+1` family forces strict conflict. The construction chooses any `N ≥ 1` with `u[2(1−u)²]^(2N+1) > 1`.
- At `u=1/8`, seven sites suffice. Both the likelihood comparison and the NCM product bound are exact, not fitted from floating-point search.

## Required validation

Run the pinned Lean build, axiom audit and Comparator/NanoDa. Fix any elaboration issues while keeping the theorem statements and paper in agreement. The current work is a source-audited draft and must not be relabelled as kernel verified without those checks.

## Next mathematical targets

1. Finish a full five-taxon single-site likelihood classification. For binary trees the expected formulas are `u/2` for a pair forming a cherry, `u²/2` for a pair crossing cherries, and `max(u²/2,u²(1−u)²)` for a pair containing the middle leaf. The present formal proof only needs and proves the split/cross upper bounds and the explicit middle-leaf lower witness. A complete classification, with constant and singleton characters, would locate the exact five-taxon MP–ML equivalence threshold.
2. Address `fischer2010.2` for `u` arbitrarily close to `1/2`. The current repeated-site construction stops working when `2(1−u)² ≤ 1`. It provides neither a positive result nor an impossibility theorem for larger taxon sets in that range.
3. Determine whether fewer than seven sites can force strict conflict. The current argument supplies a small witness, without asserting optimality.
4. Complete a broader novelty review before submission as a new mathematical result. The specific question was checked in the original 2009 preprint and 2010 publication record; targeted later-literature searches are not exhaustive.
