# All-order fixed-topology k-dissimilarity lassos: an exact rank criterion

**Question:** `huber2013.2` (Huber--Popescu 2013). **Catalogue status: Partial.** This strengthens the prior sparse-triple result to arbitrary `k >= 2`, arbitrary observation families, and arbitrary rooted equidistant tree shapes, for **edge/height-weight uniqueness on a known topology**. It does not characterize topological corralling.

## Theorem A: arbitrary subset observations

Let `T` be a fixed finite phylogenetic tree with leaf set `X`, edge set `E`, and edge lengths `l_e`. Let `F` be any family of leaf subsets of size at least two (not necessarily all the same size). Let `C_e | X-C_e` denote the split of `X` obtained by deleting edge `e`.

The minimal-subtree weight is the linear form
`D_l(A) = sum_{e in E} 1[A meets C_e and X-C_e] * l_e`.
Form the integer matrix `K[F,e]` from these crossing indicators. Then **the observed family uniquely determines every proper edge weighting of this fixed topology if and only if `rank_Q(K)=|E|`**. If the rank is deficient, one can construct *two different strictly positive edge-weight vectors with identical observed weights*, so the failure is not a boundary artifact. An exact-rational rank/nullspace algorithm therefore decides this fixed-topology lasso condition at every order.

**Proof.** An edge belongs to the minimal connecting subtree of `A` exactly when deleting that edge separates two leaves of `A`. This gives the displayed sum. If `K` has full column rank, `Kl=Kl'` implies `l=l'` for all real weights. Conversely, take `0 != v in ker_Q K`. Define `l_e=|v_e|+1`, `l'_e=l_e+v_e`. Both are strictly positive, distinct, and `Kl=Kl'`. The rational and real ranks agree because all matrix coefficients are integers.

## Theorem B: rooted equidistant k-lassos

Let `T` be a fixed rooted tree with internal vertices `V^°`. Give every internal vertex a real height `h_v`, and each leaf height zero. The length of oriented edge `p -> c` is `h_p-h_c`. Proper equidistant weightings require positive internal-edge differences and nonnegative pendant edges; strictly positive edge lengths constitute a nonempty interior.

Define `B[e,v]=1` if `v` is the internal parent of `e`, `-1` if `v` is its internal child, and zero otherwise. Set `M=K B`. Then the family of `k`-subtree observations determines **every proper equidistant height vector on the known topology** if and only if `rank_Q(M)=|V^°|`.

**Proof.** The edge length vector is `Bh`, so observations are `Mh`. Full rank implies uniqueness. For the converse, take nonzero rational `d in ker M`, extend `d(leaf)=0`, and construct a reference height vector recursively from the leaves:
`h(v)=max_{c child of v} (h(c)+|d(v)-d(c)|+1)`.
Each original edge difference and each shifted difference for `h+d` is at least `1`; both weightings are thus strictly proper and have identical `M`-observations. This proves the claim even with the original weaker pendant nonnegativity convention.

## Algorithms, minimal bases and certificates

For a fixed tree, preprocessing all edge splits takes `O(n^2)` in the direct dense representation. Building `m` observed rows and eliminating over `Q` takes polynomial time, with a simple upper bound `O(m n^2+n^3)` exact field operations (arithmetic bit complexity is separate). A row basis preserves all observable linear information. By the standard representable-matroid greedy theorem, sorting rows by arbitrary nonnegative acquisition costs and retaining a row iff it raises rank yields a **minimum-total-cost maximum-rank observation subfamily**; when rank is full, this is a minimum-cost edge-weight lasso. Rank deficiency yields a nonzero rational null vector and the positive rational ambiguity pair above.

For rooted equidistant trees use rows of `M` rather than `K`; the same greedy scheme applies and the internal-height count is the sharp number of independent observations needed whenever a full-rank selection is possible. The algorithm is **conditional on a supplied topology**. It does not infer topology from incomplete data or solve the original general corral problem.

## Existing literature / novelty boundary

The elementary linear-parameter and rank-nullspace argument is classical, and Dress--Huber--Steel (2014), *A matroid associated with a phylogenetic tree*, develops the **pairwise** matroid of edge-weight lassos. The published Pachter--Speyer (2004) full-table results and Huber--Popescu (2013) pairwise child-edge characterizations are credited background. This addendum gives an explicit **all-order** fixed-tree coefficient matrix, exact positive equidistant ambiguity certificates, and a generic polynomial rank/selection implementation. It is not claimed to solve unrestricted topological or weak `k`-lassos, and no assertion of literature priority for the generic linear-algebra principle is made.

## Lean correspondence and scope

The accompanying independent five-target Lean draft proves addition/subtraction of arbitrary finite linear-observation rows, a general nullspace/weight-lasso equivalence for every domain admitting a common feasible translate in each direction, an explicit strictly-positive translate witness, and the resulting all-positive equivalence. Tree-edge crossing, `K B` formation, recursive rooted-height feasibility and representable-matroid greedy are paper-level arguments. These boundaries are explicit rather than postulated as theorem conclusions.

**Verification:** source reviewed, uncompiled; no Lean kernel, Comparator, NanoDa, or Palomar execution or external submission. Catalogue remains **Partial** pending topology/weak-lasso characterization.
