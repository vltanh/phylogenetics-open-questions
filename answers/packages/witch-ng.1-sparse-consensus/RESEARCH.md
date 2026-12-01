# Research ledger

## Established in the draft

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
6. Exact Python code and a pinned-signature Rust integration draft are provided.

## Correction made during review

An initial informal tie illustration used `(5,5):10,(2,3):10,(1,6):1` as if the
first two values were independent endpoint labels. As cell weights the first
two concatenate, giving score 20, so that is not a counterexample. The valid
fixture uses `(5,5):10,(2,5):10,(1,6):1`; the two weight-ten cells share a column.
All recorded dense differential checks use actual recursively computed scores.

## Routes deliberately stopped

- An `O(r log k)` bound was considered but not established. The prefix frontier
  can have linearly many entries even for one input chain, so replacing its size
  by `k` is unjustified. This observation does not prove a lower bound against
  all `O(r log k)` algorithms.
- No blanket floating-point equivalence is inferred from rational proofs.
- No biological improvement is inferred from exact optimization of the existing
  surrogate objective; matching outputs preserves the kernel's intended result.
- No general-profile-HMM pruning theorem is included; that is a separate question.

## Remaining work

Compile and check Lean/Comparator/NanoDa; compile the Rust module; compare it with
the pinned upstream on real weight maps; benchmark complete pipelines; review
priority independently. HMM search can dominate end-to-end runtime, so kernel
acceleration alone cannot promise a large overall speedup.
