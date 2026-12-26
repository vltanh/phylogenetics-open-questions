# Typical phylogenetic leaf covers: exact DP and cherry-scale laws

**Catalogue question:** `king2003.1` (King--Zhang--Zhou 2003).
**Status: Partial.** Scope: all `n` and all positive edge-weighted input trees
for the full-cover optimization algorithm; all coverage fractions and two
random-tree models in the cherry-only radius regime.

## Main results

1. An **exact two-boundary dynamic program** computes a minimum-cost
leaf-only cover at *any radius*, its number of optimal selected sets and a
witness in `O(N*n^4)` arithmetic operations, or `O(n^5)` for a
degree-two-suppressed phylogenetic tree. Its states remember only the nearest
selected center and farthest still-uncovered leaf, measured from the join.
The full algorithm and exact checker are in `checks/cover_dp.py`.
2. For an unrooted binary tree on `n>=4` leaves, with edge lengths in
`[a,b]`, `2b<3a` and radius `2b<=tau<3a`, the exact minimum number
of leaf centers covering at least `m` leaves is
`max(ceil(m/2),m-c)`, where `c` is the number of cherries.
The paper also counts **all** minimum partial covers, gives weighted
full-cover costs and proves an exact matching interpretation.
3. Under the uniform unrooted PDA model and under the root-suppressed
Yule model (reassigning edge lengths after suppression), the known
cherry distributions transfer to **exact finite distributions and means**
for leaf-cover sizes, with asymptotic full-cover fractions `3/4`
and `2/3`, and sharp all-fraction limit curves.

## Novelty and literature boundary

The probabilistic cherry formulas are published work of
McKenzie--Steel (2000), Hendy--Penny and Choi et al. They are not
presented as new. Standard tree domination and dynamic programming
also have extensive prior work; this PR provides a transparent
two-boundary algorithm specialized to leaf centers, explicit count/witness
recovery, and the transfer to the oracle-cover parameter `kappa(tau,delta)`.
The exact-ID PR and branch audit found no earlier `king2003.1` work.
The existing `king2003.2` PR addresses a *different* bounded-query
reconstruction problem and was not modified. No blanket priority claim.

## Deliverables

- `docs/paper.tex`, `docs/paper.pdf`: research manuscript.
- `lean/TreeCover.lean`: source-reviewed five-target mathematical core,
  with matching independent Mathlib-only Challenge and Solution in
  `lean/palomar/TreeCover/`.
- `checks/cover_dp.py`, `checks/verify.py`: exact-rational DP and exhaustive
  reference checks.
- `docs/PRIOR_WORK.md`: paper and repository search, explicit attribution.
- `docs/THEOREM_MAP.md`: precise correspondence and *paper-only* boundaries.
- `submission/king2003.1-tree-covers-palomar.zip`: deterministic source
  archive with v0.4 metadata, pinned Lean dependency and manifest.

**Verification:** 5,460 weighted full-cover DP/brute-force comparisons
and 2,240 partial-cover/count comparisons, accounting for 28,028
optimum witnesses. Yule PGFs checked at sizes 4--30 and PDA
distributions/moments at sizes 4--20 with exact rationals.
These are finite checks, not proofs for all sizes.
All five Lean Solution targets passed the pinned build and standard axiom audit.
Comparator, NanoDa, and external Palomar submission remain pending.
