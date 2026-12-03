# Draft Lean alignment

`SubtreeNet.Defs` represents taxa by `Fin n` and each unordered split by its side avoiding taxon label 0. The Python implementation uses the other valid convention of choosing the side whose bit mask is smaller. A cyclic order is a permutation of the taxa. A split is admitted when either side is the arc between two gap positions. The projection has zero diagonal and sums over all `m`-sets containing each pair off the diagonal. The canonical weights discard the invisible splits and add their total mass divided by `m` to each pendant.

- `one_split_projection` and `projected_decomposition` state the count and linearity argument of Lemma 1 and Section 2.
- `compatible_order_transfer` and `mixed_boundary_inverse` state the order-transfer and pair-weight recovery steps of Section 2.
- `raw_internal_inverse` and `pendant_inverse` give the two inversions of Theorem 2. In the latter the manuscript's binomial coefficients satisfy the displayed hypotheses on `P` and `K`.
- `canonical_fibers` and `universal_identifiability` state the representative, equivalent inputs, and exact threshold of Theorem 2. The proof's explicit invisible-mass redistribution uses the definition of `canonical`.
- `sharp_boundary_error` states the sharp norm before division by the positive split coefficient in Theorem 3. Its four endpoints are distinct, as for a nontrivial split.

All nine proof bodies are unfinished. The published Neighbor-Net ordering theorem is used in the paper. The Python program, recognition routine, interval complexity and least-squares optimization are outside the draft Lean scope. The Challenge and Solution have identical draft declarations. Lean compilation and Comparator execution were deferred.

The Palomar metadata is checked against the v0.4 schema at revision `99c678e569c7c4c0772db297c5ddd5e4c9b6322e`, SHA-256 `25ff6b25ca4511635aff4443cf20480c15e59dddf19591c730950b442ea54fce`.
