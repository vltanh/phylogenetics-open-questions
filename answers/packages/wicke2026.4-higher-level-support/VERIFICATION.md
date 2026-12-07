# Verification

## Mathematical review

The undirected components of an individually rootable template are trees. Each component containing a hybrid is oriented away from that hybrid, and the unique component without one contains the root. A hybrid cannot reach the free component. Its descendant port labels are therefore fixed, and each reachable bridge gives exactly its full pendant taxon block after gluing. This holds with repeated signatures from distinct hybrids.

The centre conditions suffice for a common root. A centre either supports an internal root or accepts a port whose other endpoint is already required to accept the centre. Gluing at that bridge preserves all indegrees and cannot create a directed cycle across a bridge. A path between two centres remains feasible because at each other vertex one endpoint enforces the appropriate routing condition. The unique feasible centre nearest the reference has no feasible upward move. This supports the owner sum, which weighs choices once regardless of root count.

The side-message product expands factors for disjoint subtrees. Prefix and suffix products implement the exclusions without division. The partition polynomial is affine in every template's weight, so the template mass is its weight times the corresponding unit finite difference, including a zero weight. Reverse differentiation costs the same order of arithmetic operations as the forward circuit once the port masks have been indexed.

A feasible observation's root centre lies in every subtree allowed by its templates. A strict majority predicate therefore gives a subtree of more than half the empirical measure, so these subtrees intersect pairwise. Choosing the deepest of their highest vertices supplies a common centre. The level-two witness has only the incompatible pair of local modes excluded. Its local weights give total compatible product mass 84 and mode mass 24, hence conditioned support \(2/7\). The same incompatible predicates attain half in a separate two-assignment profile.

## Executable and Lean checks

The [original snapshot](https://github.com/vltanh/phylogenetics-open-questions/tree/ca8470eb6138db08eeab8fec7dbf7698ba590ff4/answers/packages/wicke2026.4-higher-level-support) reproduces the Python fixture and archive hash. Its Lean project elaborates with unfinished proofs in both the Challenge and Solution.

The canonical Python checks compare exact masses and every template marginal against exhaustive assignment and root enumeration. They also compare independently oriented mixed graphs with the hybrid signatures in the level-two example. Boundary cases include a retained degree-two blob, a generator-backed scaffold with a None vertex, an empty library, and malformed scaffold and event rows. Expected fixture output is in [checks/results.json](checks/results.json).

[Lean](lean/BlobSupport/Verified.lean) proves the adjacent-centre equivalence, unique owner under finite routing assumptions, owner partition, directed message factorization, template mass as weighted finite difference, strict-majority intersection under the subtree path law, and the rational witness calculation. The manuscript supplies the graph realization of those hypotheses, correctness of hybrid signatures, the reverse-mode implementation and complexity, and the level-two graph construction.

From the package directory, run the fixture, archive checksum, pinned build and axiom audit.

~~~sh
python3 -B checks/verify.py | diff -u checks/results.json -
sha256sum -c palomar-source.sha256
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
~~~

The standalone archive supports byte-for-byte reproduction, schema validation and Comparator replay in Lean, NanoDa and verified Con-Ron. The Challenge exposes the theorem statements and the Solution imports their proofs.
