# Review and Lean coverage

[Manuscript](paper.pdf) · [Lean proof](../lean/MuBridge/Verified.lean) · [Exact graph checks](../checks/verify.py)

## Source scope

Reichling, van Iersel and Murakami define a nonbinary network by allowing unrestricted tree outdegrees and reticulation indegrees within the ordinary network axioms. A strongly reticulation-visible network is stack-free, and each reticulation's child reaches a bridge node along a tree path. They allow length-zero tree paths. Lemma 12 finds the lowest reticulation above a known bridge in the stack-free setting. Proposition 3 recovers the bridges under semi-binarity. Section 5 asks whether ordinary μ also determines bridges and stable reticulations in the nonbinary class. [Journal version, Sections 2, 4.2 and 5](https://pure.tudelft.nl/ws/portalfiles/portal/253763142/1-s2.0-S0196885825001150-main.pdf)

The three-leaf pair has identical ordinary μ at each named vertex. The profile `(2,2,0)` belongs to the child of a reticulation in the first network and to each of two tree nodes in the second. Deleting the edge from `r` to `v` in the first network separates the `a,b` subnetwork. Both corresponding vertices in the second network lie below edges with undirected bypasses. The same reticulation in the first network lies on all root paths to `a` and `b`. Adding a common fourth leaf gives both networks a nonroot multifurcation.

The one-leaf obstruction excludes nonleaf bridge heads when only two leaves are present. The leaf-specific form of Lemma 12 then recovers every reticulation under strong visibility. For the auxiliary decoder, a visible reticulation's root path count is the minimum root-to-leaf ratio on its support. The path balance at a reticulation gives the excess indegree after processing its ancestors. Localizing the balance to a descendant subnetwork gives the bridge test. Each missing incoming edge at a descendant reticulation contributes a nonnegative, nonzero deficit.

## Formal coverage

`witness_networks` verifies the degrees, topology, stack-freeness and required tree paths to bridges. `root_reaches` gives root connectivity from the degree and order conditions. `split_multifurcation` checks the nonroot tree outdegree in the second network. `path_length_bound` shows that every directed walk fits the length bound in the recursive path count. `equal_vertex_profiles` proves the coordinate equalities, and `three_leaf_collision` proves multiset equality and differences in bridge and stable reticulation profiles. The bridge result uses undirected cuts and alternate paths, and the stability result uses directed reachability with the reticulation removed.

The proof of the sharp leaf threshold, the exponential family, the four-leaf strict variant and the decoder's general correctness are manuscript arguments. The Python fixtures check the four-leaf variant, the product construction and the decoder. The one- and two-leaf enumeration covers topologically indexed graphs with at most nine vertices.

## Reproducibility

The frozen [PR source](https://github.com/vltanh/phylogenetics-open-questions/tree/6deee9ef5ef80b94598c55e8e2b445fadee79628/answers/packages/reichling2026.2-bridge-stability) passes its Python checks and archived-file hash. Its generic bridge and indegree declarations fail elaboration on missing decidability instances, and its proof files contain holes. The pinned package builds and passes an axiom audit allowing `propext`, `Classical.choice`, and `Quot.sound`.
