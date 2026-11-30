# Exact tree interface and verification boundary

## What the Lean draft defines

`Graph n` is an actual Boolean adjacency relation on `Fin n`. Triangles are sorted triples with all three adjacencies. The two input graphs are explicit edge lists, with no realization assumption. `TriangularDecomposition` requires vertex coverage, exactly one triangle containing each edge, and at-most-one-vertex intersections. These statements imply a strict decomposition into triangular 2-tree blocks.

`TwoConnected` requires at least three vertices and an explicit path avoiding each deleted vertex between every pair of remaining vertices. A finite decreasing-parent certificate implies this independent path definition; it is not used as the definition of connectivity.

`BinaryShape` is a recursively defined full rooted binary tree. Attaching an outgroup leaf gives the ordinary unrooted binary shape. The proved identity is `inner + 1 = leaves`, so the unrooted shape has `n-2` interiors. The eight-vertex target quantifies over **every** such shape and **every** assignment from its four graph triangles to its interiors; none is surjective. Since the genuine median assignment is one such assignment, this is the exact counting obstruction in the paper.

## What is external

For a sparse cover, all graph triangles have distinct medians. Necessity in Dress–Steel (2009), Theorem 1.1, then gives Hall surplus for every nonempty subfamily of **all** graph triangles. The paper also explains this through restriction to the union of the leaves.

The Lean definition

```lean
def MedianHallPrinciple (R : Graph 21 → Prop) : Prop :=
  ∀ G, R G → HallSurplusTwo (triangles G)
```

is a named hypothesis, not an axiom. The target `repaired_no_realization` takes both `R` and a proof of that entire implication. It proves nonrealization of the explicit graph21 under that hypothesis. It does not secretly define tree realization to mean Hall surplus and does not assert that Lean has proved Dress–Steel or the tree-restriction construction.

The independent, unconditional target `repaired_count_obstruction` proves all graph hypotheses, exactly 19 triangles, and failure of Hall surplus. `repaired_local_capacity` separately proves that 15 triples cannot inject into the interior set of any binary 15-leaf shape.

## Credited algorithms

The existence criterion uses both directions of Dress–Steel and is also already present in the repository's `huber2017-minimum.1-minimal-triplet-cover-graphs` paper. The pair-deleted **inequality** equivalence is proved in Lean. Its equivalence to actual saturating matchings uses ordinary Hall's theorem in the paper; the Python augmenting-path program is checked independently but is not refined to Lean.

A positive program result certifies existence, not a constructed tree. The O(n^4) bound is the ordinary operation-count bound for triangle enumeration and repeated augmenting paths. The current eager triangle list uses O(n^3) memory on a dense rejected input.

## Scope labels

The mathematical result is **Claimed**: the original sufficiency question has a complete negative answer, with a stronger count-repaired obstruction. The formal artifact is a **source-reviewed, uncompiled draft** covering the new finite graph and counting core plus an explicit published-theorem interface. No kernel verification, axiom audit, Comparator result or NanoDa result is claimed. The uniform cycle-family proof is in the paper; Lean includes its arithmetic gap and the concrete length-four graph, not a parameterized modular-cycle graph.
