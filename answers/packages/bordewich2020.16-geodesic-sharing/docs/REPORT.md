# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

## Scope

Lean proves cost decomposition, bounded attainment, distances between surviving corners, the pair and hierarchy formulas, the cut lower bound, the triangle criterion and its application to the octahedral gates. The paper identifies the coordinate graph with the polyhedral skeleton, evaluates the gate distance sum and gives the algorithmic bounds. The sufficient condition and the weighted octahedron result concern totally split-decomposable metrics. A triangle partition must cover the demands with edge-disjoint triangles, and no cut may cross three pairwise interacting demands. Other interaction components can lie outside these criteria.

## Argument

Breaking ties by an additive secondary score makes subpaths unique. Marking intersection endpoints allows compression without double charging. Bounded potentials exclude shortcuts and allow zero edges to contract. Weak compatibility controls exterior splits at missing corners and reduces common bits to a pair of targets. The rooted proof extracts a binary hierarchy and realizes its depth differences. The octahedral proof supplies the triangle partition and excludes a crossing triple of interacting swaps for every positive weight assignment.

## Coordinate graph

The [Dagstuhl problem](https://doi.org/10.4230/DagRep.9.10.134) concerns the polyhedral tight span. The [block theorem and construction](https://arxiv.org/pdf/1804.01821#page=17) supply the identification used in Lemma 2. The Lean model describes coherent bit vectors and excludes constant corners in the octahedral orientation. The proofs of survival and shortest walks use only the finite split hypotheses. The gate result assumes the full system is a single octahedral block.

## Independent finite checks

The [checker](../checks/verify.py) compares exact shortest-path unions with the pair and rooted formulas. On small cubes it enforces pairwise bit compatibility for proper distinct columns. Degenerate projections with repeated or constant columns use the full cube as an auxiliary host. The octahedral tests use the surviving corners. They enumerate choices of shortest routes for all swaps, check the cut condition and connectivity of the interaction graph, and compare the optimum with both median constructions. These computations test selected weights. The library quantifies over arbitrary positive real weights.
