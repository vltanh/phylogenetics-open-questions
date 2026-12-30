# Scope of the claim

## Biological model

Every tree is rooted, with one occurrence of each taxon on a common nonempty finite label set. The unary stem is omitted. Every other internal node has at least two children. A legal group has at least two current labels, and in each tree it is a union of child subtrees at a single parent. Choosing all children permits an existing node cluster. The parents and the choices of children can differ across the inputs.

The group is contracted to one fresh label. A complete run ends at a singleton, so an initial singleton gives length zero. If the last instance is left uncontracted, subtract one from a complete length on at least two starting labels. The objective counts reductions of the common label set. Li's hybridization-number decomposition and the cost of individual hybridization subproblems are outside this claim.

## Formal statements

[The declaration map](docs/theorem-map.tsv) relates the numbered results to proof terms and Comparator targets.

* [Hierarchy](lean/SoftCluster/Hierarchy.lean) uses the cover relation between node clusters. [Closure](lean/SoftCluster/Closure.lean) proves termination, leastness and the characterization by pairs for arbitrary finite input families.
* [Exchange](lean/SoftCluster/Exchange.lean) inserts any minimal stable group without loss in hierarchy size. [Quotient](lean/SoftCluster/Quotient.lean) uses the literal fresh label and the subtype of outside taxa, including the image of a tree in which the group is absent as a node.
* [Greedy](lean/SoftCluster/Greedy.lean) attains a maximum hierarchy. [Runs](lean/SoftCluster/Runs.lean) quantifies over all legal runs. A nonminimal choice leaves space for an additional member of the lifted hierarchy.
* [Pairs](lean/SoftCluster/Pairs.lean) identifies the largest separating clades and proves that reachability is containment of pair closures. [Partitions](lean/SoftCluster/Partitions.lean) proves that stable partitions transport closures and compose under legal contractions.
* [Sinks](lean/SoftCluster/Sinks.lean) proves the minimal-set characterization, monotone score and weight optimization, endpoint recovery and persistence of sink sizes. [SinkRuns](lean/SoftCluster/SinkRuns.lean) proves the run correspondence and the loss bound on the fixed graph.

## Implementation boundary

Lean uses finite hierarchies, ordered taxon pairs including the diagonal, and reflexive transitive reachability. Reversed pairs have the same seed and diagonal vertices reach no distinct pair. The implementation stores unordered distinct pairs and represents implications with auxiliary vertices for whole clades. The manuscript proves this representation and its $O(qn^2)$ total operation bound on indexed labels. Parsing, machine arithmetic on unbounded integers, graph storage, Python control flow and the operation counts are outside the Lean proofs. The solvers are tested independently against exhaustive finite models.
