# A bounded search tree for Breakpoint Center parameterized by radius

Research draft — November 30, 2026. AI-generated; not independently reviewed.

## Abstract

Gramm (2003) asked whether Breakpoint Center is fixed-parameter tractable in
the maximum permitted distance to any input genome. We answer yes for signed
single-chromosome permutations with fixed ends, for arbitrarily many input
genomes. The algorithm runs in O(max(3,4d)^(2d) poly(n,k)) time for positive radius d.
It also applies to unsigned linear permutations (ordered or unordered adjacencies)
and to the standard circular models. The main obstacle is that enforcing
adjacencies can create long cycles; a naive branch over all possible cycle cuts
has a factor n. Instead, a violated radius certificate identifies at most 4d
relevant additions and cuts. When no radius certificate is violated, arbitrary
cycle cuts and a path completion suffice. The algorithm returns a center, not
merely a decision.

## 1. Problem and graph encoding

Let P_1,...,P_k be the adjacency sets of the input permutations on the same
n distinct genes, with k≥1. All sets have the same cardinality m. For any
finite sets define g(P,T)=|P minus T|. On sets of cardinality m, this is the
symmetric breakpoint metric (on adjacency sets, hence modulo reversal when
appropriate). We seek a valid genome T with g(P_i,T)≤d for every i.
For equal cardinalities g(P,T)=g(T,P), by subtracting |P intersection T|
from both cardinalities. The set inclusion
P minus T ⊆ (P minus Q) union (Q minus T) proves the triangle inequality
even without the equal-cardinality hypothesis.

**Signed linear model (original question).** Give each gene two extremities,
and join them by a compulsory gene edge. Add two distinct terminal vertices
s,t and a compulsory edge st. Let K be these compulsory edges, a perfect
matching on 2n+2 vertices. A signed permutation gives an alternating
Hamiltonian cycle K union T: follow from s, traverse each gene in the indicated
orientation, reach t, and close by st. T is the set of n+1 variable adjacency
edges. Conversely every Hamiltonian cycle containing K gives a signed
ordering by removing st and traversing from s to t. All variable edges
are unordered extremity pairs; traversing a pair backwards gives the
same edge and corresponds exactly to sign inversion on reversing an
adjacency. Edges between the extremities of a single gene are in K,
not in T. Thus the original distance (including fixed end markers)
is exactly g on T. The empty genome is trivial.

**Unsigned linear model.** Take the genes as vertices, K empty; T is an
undirected Hamiltonian path. For the directed convention use directed
Hamiltonian paths and separate in/out degree bounds of one; for fixed
unsigned ends one can instead require the s-to-t path (or add a fixed closing
arc t→s and use cycles). For undirected fixed ends, add a fixed edge st and
use cycles, and for circular unsigned genomes use Hamiltonian cycles directly.
The same proof applies. In the circular signed model K is the gene-edge
matching without st. Small degenerate circular cases (fewer than three
vertices in the unsigned simple-graph model, or a single signed gene) can
be handled directly.

In these models degree violations have constant-size obstructions. After
degree repair, each component is a path (including isolated vertices where
applicable) or a cycle. In the linear case all cycles are forbidden; in
the circular case a spanning cycle is valid and all other cycles are
forbidden. The directed versions use directed paths and cycles. In a
signed model every vertex has one K-edge, so every path component has
two distinct free extremities.

## 2. Search state and local rules

Fix R=P_1. Reject if any g(P_i,R)>2d, by the triangle inequality. If d=0,
return R when all input adjacency sets equal it and reject otherwise.
For d≥1, recursively maintain two sets D⊆R, F disjoint from R, starting
empty. A feasible target T survives the state if D⊆R minus T and
F⊆T minus R. In other words D contains required deletions and F contains
required additions. At a surviving state |D|≤d and |F|≤d, since the
target is within radius d of R and has the same size. Reject states that
exceed either bound. Put S=(R minus D) union F. Inspect the graph K union S.

**Lemma 1 (degree branch).** If the graph has a degree violation, choose
three edges at a vertex (two edges with the same source or destination
for the directed case). Call this obstruction O. Branch over edges in
O intersection (R minus D), adding one edge to D. If no such edge exists,
reject.

*Proof.* A surviving T contains all K and F edges, and its graph cannot
contain O. Therefore one edge of O that lies in R minus D must be absent
from T. One branch retains T. This gives at most three children (at most
two for directed degree violations). In fact at most two reference edges
are possible in the undirected case, but we use the looser bound. ∎

If the graph has no degree violation, list its forbidden cycle components
C_1,...,C_c, with c=0 if it is already a valid spanning cycle. Write
B_j=C_j intersection (R minus D), the removable reference edges on C_j.
If any B_j is empty, reject: a surviving target cannot remove a K or F edge.
The B_j are pairwise disjoint and subsets of S.

**Lemma 2 (cycle budget).** A surviving target misses at least one edge
from each B_j. Consequently |D|+c≤d. Reject if this fails.

*Proof.* Each forbidden cycle cannot be a subgraph of a valid Hamiltonian
path or cycle of the stipulated kind. The missed edges are distinct,
are in R minus D and are outside T. Together with D they give |D|+c
distinct members of R minus T. ∎

For any input P, calculate u(P)=g(P,S)+c. This is a worst-case upper
bound on the loss after deleting one reference edge from every forbidden
cycle and completing the resulting paths.

**Lemma 3 (completion bound).** If u(P_i)≤d for all i, return a valid
center. Delete an arbitrary edge from each B_j. The resulting graph
is a disjoint union of paths, or a valid spanning cycle. In the path
case concatenate the paths by joining free ends, closing them if
required by the model. All edges added are between distinct components,
except the last closing edge between the remaining free endpoints.
For a signed model these are variable edges, and the resulting spanning
cycle contains K. If there is a single path in a nondegenerate simple
circular model its endpoints are distinct and not adjacent already.
Directed path concatenation joins a terminal end to an initial end.
If the graph already was a spanning cycle, return S unchanged.

*Proof.* Let W be the c removed edges. The returned T' contains
S minus W, so
g(P,T')≤g(P,S)+|W|=u(P)≤d.
We need not forbid reintroducing an edge of D during completion:
the output is a globally valid center, and the search uses D only
as a witness-preserving constraint for completeness. Thus the algorithm
does not incorrectly assert local feasibility of every returned
center with respect to D. No extra constraint on new adjacency edges
is needed. ∎

**Lemma 4 (radius branch).** Otherwise choose any P with u(P)>d.
Create the following children:
1. for each e in P minus (R union F), add e to F;
2. for each e in the union of B_j minus P, add e to D.
There are at most 4d children, and at least one retains any surviving
feasible target.

*Proof.* Each first-type edge is from P minus R and each second-type
edge is from R minus P, so by the preprocessing test and equal cardinality
there are at most 2d+2d choices. Let T be a surviving feasible target.
Suppose no first-type branch survives. Then every e in P minus S
is absent from T: if e is in R, it is in D; otherwise e is a first-type
choice not in T. Hence P minus S ⊆ P minus T.
By Lemma 2 choose an edge e_j in B_j minus T for each j. If some
e_j is outside P, the corresponding second-type branch survives.
Otherwise all e_j lie in P minus T. They are distinct and belong to
S, so they are disjoint from P minus S. Consequently
g(P,T)≥g(P,S)+c>d, a contradiction. ∎

## 3. Main theorem

**Theorem 1.** Breakpoint Center on an arbitrary number k of signed
single-chromosome permutations of n distinct genes, in the original
fixed-end convention, is fixed-parameter tractable in d. The
same bound holds for unsigned single-chromosome permutations with
either ordered or unordered adjacencies, and for the circular
conventions of §1. The algorithm constructs a center in time
O(max(3,4d)^(2d) poly(n,k)) for d≥1, and polynomial time for d=0.

*Proof.* Run the rules in §2 in order: budget check, degree repair, cycle
budget, then completion or radius branch. Branches add a new edge
to D or F. Prune children that exceed the budget before recursing.
Thus |D|+|F| increases by one at each child and is at most 2d.
The number of visited feasible-budget nodes is bounded by
1+B+...+B^(2d)=O(B^(2d)), where B=max(3,4d). If there is a center,
it survives the root and the preprocessing test. At any surviving
state, neither budget rejection nor the empty-obstruction rejection
can occur; Lemmas 1 and 4 preserve a child, and Lemma 3 supplies a
valid center when no branching is needed. Strictly increasing rank
ensures that this witness-following path reaches a successful
terminal. If the algorithm returns a genome it is valid and satisfies
all radii by Lemma 3. Hence exhaustive DFS decides the instance exactly.

Per node, scan graph degrees and components, compute all set differences
and form the branch lists. The edge sets and graph contain O(n) edges
before budget rejection. With deterministic sorted-set operations and
adjacency lists, the work is polynomial in n,k (e.g. O(kn log n) using
sorting and binary searches, plus copying state). DFS without memoization
uses polynomial space in n,k,d, and d can be capped by m. Iterating d
from zero until the first success finds the optimal radius and an optimal
genome with the same FPT bound in the optimal radius. ∎

This proof does not assume that an optimal center uses only input
adjacencies; arbitrary new edges may appear in the final completion.
It also does not assume that the number of nonunanimous adjacencies is
bounded by a function of d. These points distinguish the proof from a
sum-of-distances median kernel and from a naive closest-string search.

## 4. Literature and limitations

Gramm (2003, §7.5, p. 135, question 3) explicitly asked about radius
parameterization. Gramm and Niedermeier (2002) solved the corresponding
sum-parameterized median problem, not the center. Cunha, Sau and Souza
(2024, Table 1 and conclusion) still leave radius-parameterized
Breakpoint Closest open; their FPT proof for three other metrics relies
on operation sequences, unlike our direct adjacency argument.
Their conditional lower bound against a polynomial kernel for their
Breakpoint Closest convention is consistent with an FPT search tree.
See SOURCES.md. Our searches found no later resolution; novelty
remains subject to independent review. We do not address the separate
k=3 hardness conjecture, repeated genes, or multiple chromosomes.

## 5. Verification

checks/verify.py implements the undirected signed fixed-end and unsigned
linear versions; it checks feasibility and validates every returned genome
against exhaustive enumeration of candidates for 1,620 seeded random
instances. This is finite evidence only.

The uncompiled Lean draft states the finite-set rules of §2 directly:
gap_triangle, degree_branch, cycle_budget, completion_bound,
cycle_branch and budget_depth. The graph-decomposition/encoding lemmas,
algorithm implementation and runtime accounting are proved in the manuscript
but not yet encoded in Lean. The finite-set cycle lemma assumes exactly
the cut-family properties established in §2; this is an explicit scope
boundary, not a hidden axiom or a claim of kernel verification. The
Palomar files are a draft package for these finite-set lemmas; a full
graph-model submission requires that bridge and a Comparator replay.
