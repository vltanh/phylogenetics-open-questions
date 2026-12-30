# Bridge markers and exact symmetry counts for binary semi-directed networks

For binary single-rootable semi-directed networks, bridge markers reduce label-preserving isomorphism and vertex-map counting to coloured graphs of maximum degree three on at most 8(r−1) vertices per blob of positive rank r. Nonzero counts are powers of two. On ranked inputs, refinement and parity give linear total time whenever the number of vertices in cells larger than pairs is bounded per blob, even at unbounded level.

The exact algorithm works without a level restriction. The elementary search costs $O(N+\sum_B r_B 2^{\lfloor w_B/4\rfloor})$ for unresolved sizes $w_B$ in positive-rank blobs. The paper supplies polynomial alternatives via published trivalent isomorphism algorithms and reports timings on synthetic networks. A practical worst-case bound on all binary inputs remains open.

[Paper](../../../answers/packages/vaniersel2026-metropolishastings.9-blob-isomorphism/docs/paper.pdf) · [Proof map](../../../answers/packages/vaniersel2026-metropolishastings.9-blob-isomorphism/docs/FORMALIZATION.md)
