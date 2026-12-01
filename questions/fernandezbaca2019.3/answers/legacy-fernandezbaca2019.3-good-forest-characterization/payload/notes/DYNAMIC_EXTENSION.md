# Full-run extension — historical research checkpoint

Date: 2026-11-30. Historical research checkpoint; the extension is now integrated
into the paper, Lean targets, and archive with the precise formal boundaries
stated in the manuscript. The current package status is Claimed.

## A precise online maintenance result

For a binary BuildNT profile of total size M, an exactly maximum-marked-leaf
spanning forest can be maintained at every nonterminal batch boundary in
O(M log² M) total time, including initialization. More generally, fixed
nonnegative penalties on marked internal vertices can be minimized exactly.
The result uses decremental minimum spanning forests; it does not claim a new
analysis of the existing HDT(0) replacement search or explain its experiments.

### 1. Local objective is an edge-weight objective

Let S be the current semi-universal internal vertices. At a nonterminal batch
boundary each s in S has graph degree two, and no two elements of S are
adjacent. For a spanning forest F of the current display graph and fixed
nonnegative weights w(s), give an edge xy cost

    c(xy) = [x in S] w(x) + [y in S] w(y).

Each marked vertex has forest degree one or two. Consequently

    sum_{e in F} c(e)
      = sum_{s in S} w(s) deg_F(s)
      = sum_{s in S} w(s) + sum_{s in S: deg_F(s)=2} w(s).

The first summand is independent of F. Thus minimum spanning forests minimize
the weighted internal marked set. Unit penalties maximize the number of
marked leaves. This identity applies component by component; an isolated
taxon component contributes no marked internal vertex.

### 2. Every original edge has one monotone cost change

Every display edge has a unique input-tree parent u and child v. The parent
is internal, even when the child is a shared taxon. A surviving child cannot
be semi-universal while this edge survives: the current position in its input
tree still has an ancestor of the child. A semi-universal internal parent
remains semi-universal until processed; components only split and never merge.
Therefore an original edge has the lifecycle

    cost 0 -> cost w(u) -> deleted,

where the middle transition occurs when u first becomes semi-universal.
It may begin in its middle state if u is an input root. No future deletion
order is needed. The edge is changed/deleted only a constant number of times.
The invariants also hold up to termination on an incompatible input.

### 3. Reduce monotone costs to deletions alone

Initially provide two parallel copies of every original edge: a cheap copy
of weight zero and an expensive copy of weight w(u). On marking u, delete
its cheap outgoing copies. On deleting an original edge, delete its remaining
copies. A minimum spanning forest never uses both copies, and its projection
is a minimum spanning forest for the current original edge costs. If w(u)>0,
a selected expensive copy while the cheap one survives can be exchanged for
the cheap copy to reduce cost. Zero penalties merely introduce harmless ties.

If a simple graph is required, replace the expensive copy of uv by

    u -- a_e -- v, with costs 1+w(u), 0,

using a fresh vertex a_e for each original edge, and retain the cheap direct
edge uv of cost one. At every completed logical update the zero edge a_e v is
the unique cheapest edge incident to a_e, so the cut property forces it into
every minimum spanning forest. Contracting these mandatory edges gives the
two-copy multigraph with one added to every edge cost. Every projected
spanning forest has exactly N-cc(G) edges, so its total weight differs from
the original objective by this constant at that snapshot. All gadget weights
are nonnegative; for unit penalties the three weights are simply 1, 2, 0.
For an original edge deletion, delete its direct edge if still present and
both gadget edges; the auxiliary vertex becomes isolated and is ignored.
The expanded graph has N+E vertices and at most 3E edges, with at most 3E
deletions over the run. Equal weights can use the usual fixed edge tie order.

### 4. Runtime and BuildNT interface

Holm, de Lichtenberg, and Thorup (2001), Theorem 6, gives a deletions-only
minimum spanning forest structure with initialization and any deletion
sequence costing O(m log² n) total time. This is their decremental MSF result,
not their O(log⁴ n) fully dynamic MSF result. Applied to the expanded graph,
it gives O(M log² M) total work.

Maintain the projected original forest in an Euler-tour representation using
the O(1) changes returned by each auxiliary MSF update. A marking changes
weights but not original graph components, so it does not trigger BuildNT's
component bookkeeping. On a logical original-edge deletion, update the
semi-universal data only after all gadget deletions and only if the original
component genuinely splits. The standard smaller-component bookkeeping
therefore still costs O(M log M) over the run. Pending auxiliary states need
not be exposed to BuildNT. Each marking processes the two surviving outgoing
edges of its internal vertex, so marking overhead is O(M).

This establishes an exact efficient online maintenance result in the binary
case. It retains the source's O(M log² M) asymptotic bound while choosing the
best forest for the paper's explicitly stated leaf objective. It is a
theoretical algorithm using an established dynamic data structure, not a
claimed practical implementation or an O(M log M) improvement.

## Stronger preprocessing-resistant negative family

For m >= 1 use distinct taxa z,x_1,y_1,...,x_m,y_m, with rooted triples

    T_i = (x_i y_i) | z.

Write r_i for its root and q_i for its cherry parent. The display graph has
edges zr_i, r_iq_i, q_ix_i, q_iy_i. It is itself a tree: it has 4m+1 vertices,
4m edges, and all vertices connect to z. All m roots are initially
semi-universal and have degree two in its unique spanning tree. Deleting
them leaves one isolated z and m cherry components. In each cherry component,
q_i is the sole semi-universal internal vertex and again has tree degree two.
Thus every nonterminal batch has zero marked leaves, regardless of the
maintained forest, throughout the execution. All inputs are rooted triples.

The same family survives the stated PPSS preprocessing: character i has ones
at x_i,y_i, a zero at z, and unknown states at all other taxa. Each column has
two ones and a zero, so it is nontrivial under the source's Section 3.3 rule.
The bipartite PPSS graph is a disjoint union of m two-edge cherry stars;
each character is semi-universal in its component and has forest degree two.
The completion with precisely these disjoint two-taxon clusters is compatible.

This refutes any unconditional positive marked-leaf fraction, including on
rooted triples. It does not make the run expensive: deleting genuine forest
edges needs no replacement. Good-leaf fraction and total search work are
different objectives.

## Offline benchmark (background, not a new contribution)

Given any complete edge-deletion transcript in advance, a maximum spanning
forest weighted by deletion time restricts to a spanning forest at every
time. This is the standard offline connectivity construction. For binary
marked batches it is simultaneously snapshot-optimal, since its restriction
to G-S spans every component of G-S. All its cuts are genuine splits, so the
sum of smaller-side sizes is O(N log N) by halving. Obtaining the transcript
first does not improve the online algorithm. This observation should not be
presented as a new general graph theorem or as settling question .1.

## Primary sources checked in this extension

1. Fernández-Baca and Liu (2019), Sections 3.3, 4.1, 4.2, 7 and 8:
   https://www.mdpi.com/1999-4893/12/3/53
   Section 3.3 excludes trivial IDPP columns; Section 4.1 processes input
   roots and subsequently semi-universal vertices top-down. Section 8 calls
   a forest good when many semi-universal vertices have just one tree edge,
   without a numerical threshold.
2. Holm, de Lichtenberg, and Thorup (2001), Section 4, Theorem 6:
   https://u.cs.biu.ac.il/~rodittl/p723-holm.pdf
   https://doi.org/10.1145/502090.502095
   Theorem 6 includes initialization and the entire deletion sequence in
   O(m log² n) total time. Their fully dynamic Theorem 8 instead has log⁴.
3. Bernardini, Bonizzoni, and Gawrychowski (2021):
   https://ir.cwi.nl/pub/31064/31064.pdf
   Their optimal O(nm) IDPP algorithm remains distinct: their forests may
   use edges absent from the underlying graph (Section 2, p.175), and they
   do not optimize the marked-leaf objective of an actual display subgraph.

Searches for the exact original question, BuildNT/HDT(0) forest analysis,
dynamic maximum marked-leaf optimization, and decremental MSF were refreshed.
The general MSF and offline connectivity ingredients are established results;
the integrated contribution is the exact monotone-weight reduction for binary
BuildNT and its preprocessing-resistant full-run obstruction.

## Final integration boundary

The weighted incidence identity, exact forest minimizers, actual parent-edge
bridge, copy cost attainment/lower bound and optimum correspondence, monotone
copy sets, and shifted cost identity are now proved by complete Lean source
drafts. Actual rooted-triple root and post-root cherry obstructions are also
included. The elementary simple-gadget cut/contraction and BuildNT lifecycle
are paper proofs; HDT Theorem 6 is an explicitly cited external algorithmic
theorem. No full BuildNT or MSF program refinement is claimed. The independent
checker passed 700 weighted snapshots and 100 rooted-triple families.

The positive-fraction question is negative under any positive threshold.
The original word 'good' is informal; the package's Claimed status refers to
these precise results. Scan-bound question .1 and empirical question .2 are
separate and are not claimed solved. Lean was not compiled.
