# Formalization scope

The draft uses finite contexts, a single autonomous transition matrix and emission probabilities depending on the new regime and observed context. It has both the context-ending initial law and the first-hidden-state convention from the cited model. Finite observation laws are specified at the theorems' data length and are obtained by summing the hidden path product.

| Paper | Lean targets |
| --- | --- |
| Lemma 1, data blocks and context gauge | `block_factorization`, `block_gauges` |
| Proposition 2, observable tensor and uniqueness | `observable_kruskal_slices`, `normalized_slice_uniqueness` |
| Theorem 3, exact recovery in both initial conventions | `exact_identifiability`, `source_initial_identifiability` |
| Theorem 4, proper exceptional polynomial in each of three model domains | `generic_conditions` |
| Corollary 5, minimum regime count at fixed memory and no reduced memory at the same count | `minimality` |
| Proposition 6, two strict-positive obstructions | `nongeneric_obstructions` |

`Generic` expresses a proper algebraic exception by a polynomial witness whose restriction to the indicated positive domain takes a nonzero value. The paper establishes density on the corresponding free affine coordinates and gives the stationary rational parametrization. The tensor statements express uniqueness after fixing the row-sum and first-slice scaling. The proof using Kruskal ranks and the passage from smaller memory to a kernel ignoring the oldest symbol are specified in the manuscript.

The nine draft proofs remain unfinished. Lean compilation and Comparator were deferred. The Python checks are independent of Lean.
