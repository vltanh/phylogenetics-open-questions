# Weighted tree-path certificates

[Waddell, Ota, and Penny](https://doi.org/10.1007/s00239-009-9268-8), Table 1 and the Discussion on p. 297, fix the fitted tree and ask for an efficient maximum-weight collection of nonintersecting paths. Appendix 1 gives the fitted maximum-likelihood tree as a binary Newick. Its chosen root has degree two. All other interior vertices have degree three. Two leaf paths meeting at an interior vertex each use a pair of incident edges, so they share an edge. Two paths meeting at a leaf share its sole edge. Vertex and edge disjointness therefore coincide for the original fitted tree. The disjoint leaf pairs on a four-leaf star give an edge-disjoint packing with paths that meet at the center.

[Arnold and Stadler](https://doi.org/10.1186/1748-7188-5-25) give an exact weighted edge-disjoint objective in Eq. (1), a binary dynamic program with traceback in Eqs. (2) and (3), and a multifurcating algorithm with local weighted matchings in Eqs. (4) to (9). The published algorithm and its TARGETING implementation resolve the original question independently. The [endpoint-path manuscript](paper.tex) treats vertex-disjointness on arbitrary trees with a different algorithm based on postorder vertex prices and preorder traceback.

## Lean scope

The [certificate library](../lean/WeightedPaths/Main.lean) uses the literal finite parent-depth, request-path and price definitions.

- `certificate_bound` sums the request inequalities over the disjoint path union and uses nonnegative prices on its complement.
- `certificate_optimal` proves that matching packing weight and feasible price total attain the supremum of all packing weights.
- `prices_feasible` uses the finite supremum in the postorder equation to prove that any price vector satisfying that equation is nonnegative and bounds every request.
- `linked_values` proves the additive offset identity that preserves point values when a root changes.

Existence of the postorder prices, attainment by a tight packing, the reserved-path cost recurrence, the binary-tree disjointness equivalence, the data structures and the running-time bounds are manuscript results. The sparse solver implements offline lowest common ancestors, additive disjoint-set potentials and traceback in Python. The dense quadratic method and the weight-query lower bound are established in the manuscript.

## Replay

The pinned toolchain for the Lake project is Lean 4.37.0-rc1. The Challenge and Solution are standalone Mathlib modules with identical finite tree definitions and statement headers. The library and Solution use only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`. Challenge proof placeholders are part of the comparison interface.

    python3 checks/check.py
    (cd lean && lake build)
    (cd lean && lake env lean scripts/Audit.lean && lake env lean scripts/AuditSolution.lean)
    (cd lean && lake env lake comparator --config=palomar/WeightedPaths/comparator.json)
    (cd submission && sha256sum -c SHA256SUMS)

The independent exact subset oracle compares signed rational optima under varying roots and both leaf-only and unrestricted endpoints. Checks cover duplicate requests, the singleton with no requests, the multifurcating distinction, additive potentials and a dense binary caterpillar with prescribed high-weight cherries.
