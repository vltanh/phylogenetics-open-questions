# Generalized optimal realization: mathematical checkpoint

Status: **Partial — unformalized stronger research checkpoint**.
The main paper now uses the published pairwise sparsifier and a proved literal
binary-tree witness transport theorem. Its conservative bound is `s+s^4`, where
`s=n+sum(|A|-2)`. The sharper direct `p(p-1)` argument below is retained for
future work and is **not a theorem claimed by the paper or the Lean target**.
The assertions below have detailed mathematical arguments and finite exact
checks, but no completed literal graph-level Lean formalization. Do not promote
this checkpoint to a solved catalogue claim.

## Original problem and input convention

Pachter--Speyer (2004), Problem 2, asks for a minimum-total-edge-length graph
realizing an `m`-distance map. The definition immediately before Problem 2 is
on `X^m`, including repeated arguments. Consequently it specifies the Steiner
tree weight of every terminal subset of size at most `r=min(m,|X|)`.
The later tree-reconstruction theorem instead uses distinct `m`-subsets.
These two input conventions must not be conflated.

Graphs below are finite, undirected, with nonnegative edge weights and labelled
terminals. Strictly positive pairwise data ensure that contracting zero-weight
components never identifies two terminal labels. A realization may have
arbitrarily many additional vertices. For a subset A of terminals, `s_G(A)`
is the minimum weight of a connected subgraph containing A.

## Claim 1: a uniform finite reduction

Let F be any finite family of terminal subsets of size at least two, let n be
the number of terminals, and put

```
b = sum_{A in F} (|A|-2)
p = sum_{A in F} (2|A|-3)
B = n + b + p(p-1).
```

For every positive-weight graph G there is a graph H with at most B vertices,
with `s_H(A)=s_G(A)` for every A in F, and with total edge weight no greater
than that of G. If the demands jointly connect all terminals (in particular
if all pairs are present), H may be connected. This is a weighted topological
minor obtained by deleting edges and suppressing nonterminal degree-two
vertices; parallel edges may be replaced by their shortest representative.

### Proof, with the two essential uncrossing details

Order the finitely many edges. Compare edge sets lexicographically by their
ordinary total weight and then by their sum of distinct binary edge priorities.
The latter distinguishes all edge sets. For each A, choose the uniquely least
connected edge set containing A. Positivity implies that it is a tree, and that
every leaf belongs to A. A tree with at most |A| leaves has at most |A|-2
vertices of degree at least three. Mark A and those branch vertices; suppressing
unmarked degree-two vertices partitions the chosen tree into at most 2|A|-3
simple paths.

Each such path is a globally least path between its endpoints, for the same
lexicographic order. Indeed remove its internal vertices and edges from the
chosen Steiner tree. The remaining graph has two components, both containing
a path endpoint, and all A-terminals remain. If a better path existed, adjoining
it would reconnect those components. Any overlap with the remaining edges can
only decrease the cost of the union. Trimming cycles and nonterminal leaves
therefore produces a strictly better A-connector, a contradiction. The argument
does not require the replacement path to be internally disjoint from the tree.

Globally least paths have consistent least subpaths. If two such paths share
vertices u and v, their u--v subpaths are equal, because any smaller subpath
could replace the old one and the binary priorities exclude a tie between
different edge sets. Their intersection is consequently a (possibly trivial)
path and has at most two endpoints.

Take the union U of all the selected Steiner trees, or equivalently of the at
most p path pieces. Every vertex of U outside the terminals and the at most b
selected-tree branch vertices which has degree at least three is an endpoint
of the intersection of two different path pieces: choose two pieces using
different local incident-edge pairs. If the vertex were internal to their
common path, both local pairs would coincide. Charge the vertex to the first
such pair and one of its at most two intersection endpoints. There are at most
`2*binom(p,2)=p(p-1)` charges. Vertices of degree one are marked because every
piece endpoint is marked. Suppressing the remaining unmarked degree-two
vertices leaves at most B vertices.

Deletion preserved every required weight: U is a subgraph of G and contains
a minimum connector for each A. Series suppression preserves connector weights
in both directions. A connector uses both edges incident to a suppressed
nonterminal vertex or can discard its dangling part. Replacement of parallel
edges by the shortest one likewise preserves all minimum connector weights.
Neither deletion nor these reductions increases total edge weight. This proves
the claim. Zero edges in an initial graph may first be contracted; if zero
pairwise distances occur, labels can be retained as zero-length pendant copies.

## Claim 2: exact global optimization by finitely many rational LPs

For all-through-r data, use F consisting of all subsets of sizes 2 through r.
Enumerate all simple graph topologies with n labelled terminals and at most B
vertices. For a topology E, enumerate for every A a connected edge set F_A
containing A. In the chamber selected by this tuple impose

```
w_e >= 0                                              (e in E)
sum_{e in C} w_e >= D(A)                               (C connects A)
sum_{e in F_A} w_e = D(A)                              (A in F).
```

Minimize `sum_e w_e`. There are finitely many chambers, each an explicitly
specified closed rational polyhedron. A chamber is feasible exactly when its
chosen connectors witness the required minima. A nonempty chamber has an
attained minimum, because its objective is nonnegative and bounded sublevel
sets lie in a compact box. Claim 1 implies that the minimum of these finitely
many LP minima is the unrestricted graph optimum. This also proves existence.
For rational data a rational basic optimal point exists. Standard determinant
bounds give polynomial encoding size in B and the encoding length of the data.
Zero-weight edges may be contracted afterwards. The solver is exact and
terminating, with no practical polynomial-time claim.

## Claim 3: NP certificates for variable m under the original input convention

Write `q=sum_{j=2}^r binom(n,j)`. Then p <= (2r-3)q and b <= (r-2)q, so B is
polynomial in n,r,q. A graph and rational weights from Claim 2 have polynomial
encoding length. To check them, run the classical exact Steiner dynamic
program for each requested subset, in `O(3^r B + 2^r B^2)` arithmetic operations
up to standard logarithmic factors. Because the explicit original data include
all subsets of any fixed r-set, `q >= 2^r-r-1`; hence this verifier is polynomial
in the actual input length even when r is variable. Recognition and the
bounded-total-length decision problem are in NP. The latter is NP-complete
for the general problem allowing m=2 by the published pairwise optimal-
realization hardness theorem. No fixed-m>=3 hardness claim follows.

## Prior results that must be credited

- Pachter and Speyer, *Reconstructing Trees from Subtree Weights*, Applied
  Mathematics Letters 17 (2004), 615--621; arXiv:math/0311156, Problem 2.
- Imrich, Simões-Pereira, Zamfirescu, *On optimal embeddings of metrics in
  graphs*, JCT B 36 (1984), 1--15, DOI 10.1016/0095-8956(84)90009-1:
  existence and bounded-graph arguments for pairwise metrics.
- Dress, *Trees, tight extensions of metric spaces, and the cohomological
  dimension of certain groups*, Advances in Mathematics 53 (1984), 321--402:
  the O(n^4) pairwise optimal-realization bound is known.
- Krauthgamer, Nguyen, Zondiner, *Preserving Terminal Distances Using Minors*,
  SIAM J. Discrete Math. 28 (2014), 127--141, DOI 10.1137/120888843:
  consistent shortest-path union and degree-two suppression for pairs.
- Baldisserri and Rubei, *On graphlike k-dissimilarity vectors*, Ann. Comb.
  18 (2014), 365--381, DOI 10.1007/s00026-014-0228-7: graph realizability
  for distinct (n-1)-subset weights, not arbitrary hidden-vertex optimum.
- Baldisserri and Rubei, *Graphlike families of multiweights*, arXiv:1606.09183v3:
  fixed-vertex-set recognition; hidden-vertex minimum-total-length optimization
  is not its conclusion.
- Dreyfus and Wagner, *The Steiner problem in graphs*, Networks 1 (1971),
  195--207, DOI 10.1002/net.3230010302: the exact Steiner dynamic program.

Possible future contribution: the explicit p-path bound as a sharpening of the
main paper's pairwise-transport bound. Publication novelty remains subject to
specialist review. Pairwise existence, the n^4 argument, and the dynamic program
are not new. The main paper's current formal boundary and source dependencies
are documented in `FORMAL_ALIGNMENT.md`.
