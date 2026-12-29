# Consensus kernel

1. The upstream objective has sparse support: each of the selected HMM alignments
   is a strict partial matching, so union size is at most `k min(n,m)`.
2. Classical endpoint Bellman DP gives the exact dense optimum using that support.
3. Dense tie choices depend on the current rectangle's boundary column. A naive
   global last-endpoint preference does not reproduce them.
4. The boundary selector is exact: boundary-column maximum with greatest row,
   else minimum optimum row with greatest column. One Fenwick prefix summary and
   one exact-column summary implement it.
5. Same-row updates must be delayed until all row queries complete. Zero-weight
   supplied keys must remain in coordinate compression to preserve source ties.
## Limits

The prefix frontier can have linearly many entries even for a single input chain. The support bound alone gives no logarithmic dependence on the number of HMMs. The [Rust tests and benchmark](checks/REVIEW.md) take a fixed map. HMM search can dominate end-to-end runtime.
