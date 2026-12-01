# Status: Partial

Question `matsen2013-closest-leaf.2` asks broadly for improved ADCL algorithms
using tree geometry. This package supplies a complete one-swap evaluator for
finite atomic demand on weighted trees. It leaves the broader question open.

## Established in this draft

- An exact, tie-safe exchange identity using the true first and second distinct
  selected facilities; existence and singleton boundaries are included.
- A structural separator certificate using finite sets and Boolean edge cuts,
  from which the cone-sum and exchange-score identities are derived.
- A centroid implementation with shared offline query sorting and an
  `O(N log N + (M+F) log²N + kF log N)` complete-pass operation count.
- An exact rational implementation checked against independent direct minima
  and a Floyd–Warshall distance oracle.
- A source-reviewed Lean draft with one-to-one coverage of all eight numbered
  results, represented by 11 Palomar targets.

The operation count is justified in the paper's implementation section, outside
the numbered, certificate-conditional Lean results. It is not kernel verified.

## Existing answers credited

[Tamir](https://doi.org/10.1016/0167-6377(96)00021-1) and
[PARNAS](https://doi.org/10.1093/sysbio/syad028) already supply exact global
optimization. [Resende–Werneck](https://doi.org/10.1007/s10479-006-0154-0) and
[FastPAM](https://arxiv.org/abs/2008.05171) already remove a naive factor of `k`
from generic swap evaluation. [SOLE](https://web.cs.dal.ca/~mhe/publications/cocoon23_localeffects.pdf)
and earlier tree data structures establish the separator technique. The
[original paper](https://doi.org/10.1093/sysbio/syt044) already handles continuous
mass using quadratic refinement of leaf Voronoi regions. None is presented here
as a newly solved open problem.

The inspected sources did not provide this particular colored, batched
tree-swap evaluator. Literature priority remains unconfirmed.

## Remaining research

1. Compare wall-clock time, memory, and full optimization quality with a
   tree-specialized FastPAM implementation and PARNAS on real placement trees.
2. Maintain nearest pairs and cone tables incrementally across accepted swaps.
3. Remove the logarithmic output overhead, or find a best-swap method that
   avoids materializing every score. No lower bound rules this out here.
4. Integrate continuous edge densities directly without relying on a potentially
   quadratic atomic refinement; the 2013 refinement itself is already known.
5. Extend the formal development to construct the certificate from an arbitrary
   finite weighted tree, prove the centroid depth and two-label traversal,
   connect the sorted sweeps, and verify operation counts.

## Validation state

| Check | State |
| --- | --- |
| Rational implementation versus independent finite oracles | Passed; see `checks/results.json` |
| Source signatures and independent definition copy | Passed; 11 targets |
| Source scan for proof placeholders/nonstandard axiom declarations | Passed |
| Exact pinned Mathlib API source review | Performed; see `REVIEW.md` |
| PDF build and page-by-page visual inspection | Passed |
| Lean elaboration/kernel checking | Not run, as requested |
| Enforcing axiom audit / Comparator / NanoDa | Packaged, not run |
| Palomar registration/submission | Not performed |
| Independent human or original-author review | Not obtained |
