# Fixed-parameter tractability of Breakpoint Center by cycle-aware adjacency branching

Research draft — 30 November 2026. AI-assisted proof, not peer reviewed.

## Abstract

Breakpoint Center asks for a gene ordering at breakpoint distance at most \(d\) from each of \(k\) input orderings. Gramm (2003) asked whether it is fixed-parameter tractable in \(d\); Cunha, Sau and Souza (2024) leave the corresponding closest-permutation question open. We prove an exact bounded-search algorithm of depth at most \(2d\) and branching degree at most \(\max(3,4d)\). The proof is based on a reference adjacency set, forced insertions and deletions, and a charging argument for the edges temporarily removed to destroy cycles. It works for signed orderings with fixed sentinels and unsigned permutations with directed or undirected adjacencies. The algorithm has polynomial work per node, does not bound the number of input genomes, and returns an exact optimal center by increasing the radius.

## 1. Problem and main theorem

For signed orderings of the same \(n\) distinct genes, introduce fixed initial and terminal sentinels \(s,t\). A gene has two extremities; reversing its sign reverses the order of its extremities. An adjacency is the unordered pair joining the right extremity of one item to the left extremity of the next. A sentinel has one extremity. Thus internal adjacency equivalence \((a,b)\sim(-b,-a)\) is encoded by the same pair. Let \(E(P)\) be the \(n+1\) adjacency edges of a signed ordering \(P\). Define
\[
\delta(P,Q)=|E(P)\setminus E(Q)|.
\]
Because all sets have the same size, this is symmetric. It is the breakpoint count with the endpoint convention of Gramm's signed linear orderings. If unsigned permutations are used instead, let \(E(P)\) consist of the \(n-1\) successive pairs of its elements, ordered for the directed convention and unordered for the undirected convention. Reversal of the entire ordering is immaterial in the latter convention. The same distance definition applies.

**Theorem 1 (main result).** For any \(k\ge1\), given \(k\) such orderings on \(n\) genes and \(d\ge0\), deciding and finding a center at distance at most \(d\) is possible in
\[
O\bigl((\max(3,4d))^{2d+1}(kn+n^2+1)\bigr)
\]
elementary word-RAM operations, with polynomial working space by depth-first search. In particular, the problem is fixed-parameter tractable in \(d\) alone, without any restriction on \(k\). The claim applies to signed orderings and both unsigned conventions defined above.

A zero-gene or one-gene trivial case can be decided directly (the signed one-gene case can also use the general algorithm). For \(d=0\), compare every input adjacency set with the first. Empty input, if allowed, is vacuously feasible. Hereafter assume nonempty input and positive radius.

The following proof is constructive. Use a complete edge universe (all pairs of distinct extremities or vertices, ordered when directed). Edges in the input never repeat. Write \(R=E(P_1)\) for a reference, \(Q_i=E(P_i)\) for the inputs, and \(W\) for the adjacency set of a hypothetical valid center.

## 2. Set arithmetic and branching constraints

**Lemma 2 (directed set difference triangle).** For finite sets \(A,B,C\),
\[
|A\setminus C|\le |A\setminus B|+|B\setminus C|.
\]
Indeed \(A\setminus C\subseteq(A\setminus B)\cup(B\setminus C)\). Count the union by the sum.

Equal cardinality of \(A,B\) also gives \(|A\setminus B|=|B\setminus A|\), by subtracting \(|A\cap B|\) from both. Hence reject immediately if any \(|Q_i\setminus R|>2d\); otherwise every input differs from \(R\) in at most \(2d\) edges in each direction. This test is necessary by Lemma 2 with \(W\) between \(Q_i\) and \(R\).

The search records two sets \(D\subseteq R\) and \(F\subseteq E_{\rm universe}\setminus R\), initially empty. The meaning for a witness is \(D\cap W=\varnothing\) and \(F\subseteq W\). In particular any valid witness has \(|D|,|F|\le d\). Reject a state exceeding either budget. Put
\[
G=(R\setminus D)\cup F.
\]
The state is a bookkeeping device, not necessarily a consistent ordering. Each permanent branch inserts a fresh edge into \(D\) or \(F\), reducing the remaining budget \(2d-|D|-|F|\) by one. Only witness-preserving branches are needed for completeness.

**Lemma 3 (bounded candidate sets).** Suppose \(|R|=|Q|\), \(|Q\setminus R|\le2d\), \(A\subseteq Q\setminus R\), \(B\subseteq R\setminus Q\). Then \(|A|+|B|\le4d\). Proof: equal-cardinality symmetry and monotonicity of cardinality give the two bounds \(2d\).

**Lemma 4 (local conflict).** If \(S\) is a finite set of incompatible edges (no feasible \(W\) contains all of \(S\)), and \(F\subseteq W\), then some edge of \(S\) is absent from both \(F\) and \(W\). Choose an edge in \(S\setminus W\); it cannot be in \(F\). If \(S\subseteq G\), this edge is in \(R\setminus D\).

For signed orderings the incompatibility is two variable edges sharing an extremity. For directed unsigned orderings it is two edges with a common tail or a common head. For undirected unsigned orderings it is three edges at a vertex. A branch deletes one edge of the conflicting pair or triple not in \(F\), considering all such deletions; if there is none, reject. A witness-preserving child exists by Lemma 4. These branchings have at most three children. After all local conflicts have been dealt with at the current node, the following structural completion applies.

## 3. Completion after temporary cycle cuts

**Lemma 5 (completion certificate).** Suppose \(G\) has no local conflict. In polynomial time we either find an obstruction certifying no feasible witness containing \(F\), or produce disjoint edge sets \(L_z\subseteq G\), indexed by a set \(Z\subseteq G\setminus F\), with \(z\in L_z\), and a feasible adjacency set \(C\) satisfying \(G\setminus Z\subseteq C\). Each feasible witness must omit at least one edge of each \(L_z\).

*Signed case.* Fix an auxiliary matching \(K\) pairing the two extremities of each gene and pairing the two sentinels. A signed ordering corresponds bijectively to a perfect variable matching \(W\) for which the union of the fixed and variable matching is a single alternating cycle. The two edge colors remain distinct even when the endpoints are identical. To decode, traverse that cycle from \(s\) without taking the fixed sentinel edge, reading gene orientation from the first extremity encountered; finish at \(t\). Conversely, the variable adjacencies of an ordering have this property. Since \(G\) is a partial matching, the colored union with \(K\) has components that are alternating paths or alternating cycles (including two-edge cycles). If the single component is already a cycle, return \(C=G\), \(Z=\varnothing\). Otherwise each cycle is proper and cannot occur as a component of any feasible matching containing its variable edges: every vertex in it already has both incident edges, so no vertex outside can connect to it. Let \(L\) be the variable edges of such a cycle. If \(L\subseteq F\), reject; otherwise choose any \(z\in L\setminus F\), set \(L_z=L\), and remove \(z\) temporarily. Distinct components have disjoint variable edge sets. What remains is a disjoint union of alternating paths, each with two distinct unmatched extremities. List the paths in any order; link the second endpoint of path \(j\) to the first endpoint of path \(j+1\) cyclically. All newly used endpoints were unmatched and each is used once. The resulting matching together with \(K\) is one alternating cycle. Thus \(C\) contains \(G\setminus Z\). One path is closed by joining its two endpoints. Parallel edges with different colors are permitted, so the zero-gene convention also works.

*Unsigned case.* For the undirected model the degree bound gives isolated vertices, paths and cycles. For the directed model indegree and outdegree at most one give isolated vertices, directed paths and directed cycles (including two opposite directed arcs). A Hamiltonian path cannot contain all edges of any cycle, even a spanning cycle. If the variable edges of a cycle lie in \(F\), reject. Otherwise temporarily remove one nonforced edge per cycle. Distinct cycles are disjoint. Join the resulting paths end-to-start in any order, orienting each undirected path arbitrarily; directed paths keep their original orientation. Singletons have the same start and end. This yields a Hamiltonian path \(C\) containing all retained edges. In either case the construction uses adjacency lists, with at most linearly many components and edges.

The candidate \(C\) need not respect the permanent exclusions \(D\). It is a **global** valid ordering, not a certificate of feasibility within the node constraints. This relaxation is intentional: we return it only if it passes every original radius constraint. For completeness, a true witness at this node still respects \(D,F\). No step uses the temporary cuts as permanent deletions.

## 4. The cycle-aware branch rule

Put \(H=G\setminus Z\) after the temporary cuts. If \(C\) is within distance \(d\) of every \(Q_i\), return \(C\). Otherwise choose an input \(Q\) with \(|Q\setminus C|>d\).

**Lemma 6 (cycle branch).** Let \(G,Z,F,Q,W\) be finite sets, \(Z\subseteq G\), \(F\subseteq W\), and let \(L_z\subseteq G\) for each \(z\in Z\) be pairwise disjoint. Assume each \(L_z\) has an edge outside \(W\), and
\[
|(G\setminus Z)\cap Q|<|W\cap Q|.
\]
Then at least one holds:
1. there is \(e\in W\cap Q\) with \(e\notin G\);
2. there are \(z\in Z\cap Q\) and \(e\in L_z\) with \(e\notin Q,\ e\notin F,\ e\notin W\).

*Proof.* Suppose neither holds. Then \(W\cap Q\subseteq G\cap Q\). For every \(z\in Z\cap Q\) choose \(e_z\in L_z\setminus W\). Since \(F\subseteq W\), \(e_z\notin F\), so absence of alternative 2 implies \(e_z\in Q\). Thus \(e_z\in(G\cap Q)\setminus W\). The choices for different \(z\) are distinct since the \(L_z\) are disjoint. This is an injection and gives
\[
|Z\cap Q|\le |(G\cap Q)\setminus W|.
\]
Partition \(G\cap Q\) first by \(Z\) and then by \(W\). The first partition gives \(|G\cap Q|=|(G\setminus Z)\cap Q|+|Z\cap Q|\); the second gives \(|G\cap Q|=|W\cap Q|+|(G\cap Q)\setminus W|\). Subtracting proves \(|W\cap Q|\le |(G\setminus Z)\cap Q|\), a contradiction. \(\square\)

For a valid witness \(W\), the violated constraint implies
\[
|W\cap Q|\ge |Q|-d > |C\cap Q|\ge |H\cap Q|.
\]
Lemma 5 supplies exactly the hypotheses of Lemma 6. Alternative 1 is an insertion from \(Q\setminus(R\cup F)\): an edge outside \(G\) that is in \(R\) would be in \(D\), contrary to witness compatibility. Alternative 2 is a deletion of an edge of \((R\setminus D)\setminus Q\) lying on a cycle with a temporary cut in \(Q\), because \(L_z\subseteq G\) and the edge is not forced.

Accordingly branch over the following two sets:
\[
A=Q\setminus(R\cup F),\qquad
B=((R\setminus D)\setminus Q)\cap\bigcup_{z\in Z\cap Q} L_z.
\]
For each \(e\in A\) recurse with \((D,F\cup\{e\})\); for each \(e\in B\) recurse with \((D\cup\{e\},F)\). Discard children exceeding the respective budget. A compatible valid witness guarantees that at least one of these children preserves it; the edge is fresh and its insertion/deletion fits the budget. Lemma 3 gives at most \(4d\) children. No search over arbitrary novel adjacency pairs is required.

## 5. Complete algorithm and proof of Theorem 1

~~~text
R = first input adjacency set
if any input Q differs from R by more than 2d: return NO
search(D,F):
    if |D| > d or |F| > d: return NO
    G = (R minus D) union F
    if a local conflict S exists:
        recurse on D plus e for every e in S minus F
        return the first successful answer, or NO
    construct certificate (Z, L, C) by Lemma 5
    if construction rejects: return NO
    if C satisfies all inputs: return C
    select a violated input Q
    for e in Q minus (R union F):
        recurse on F plus e
    for e in ((R minus D) minus Q) intersect
             union of L[z] over z in Z intersect Q:
        recurse on D plus e
    return the first successful answer, or NO
return search(empty,empty)
~~~

Each YES explicitly returns a feasible global ordering that passes all distance tests, giving soundness. For completeness, follow any fixed valid witness \(W\) starting at the empty state. A compatible state cannot exceed the budgets. If it has a local conflict, Lemma 4 produces a witness-compatible child. If not, Lemma 5 cannot reject since a forced proper cycle contradicts witness feasibility. Either the candidate passes or Lemma 6 produces a compatible child. Every such child consumes one unit of budget. Once the budget is exhausted, failure or further compatible children are impossible, so some visited candidate must pass.

For clarity, the search induction used here has the following abstract formulation, which is also in the Lean package.

**Lemma 7 (search soundness and completeness).** Let \(N\) be a type of states, \(X\) a witness type, \(good:X\to Prop\), \(fits:X\to N\to Prop\), and \(r:N\to\mathbb N\). A step either accepts, or returns a finite list of children (empty list means rejection). Acceptance implies existence of a good witness. Whenever \(w\) is good and fits a state that does not accept, there is a listed child fitting \(w\) with strictly smaller \(r\). Define \(run(0,x)\) to accept exactly when the step accepts, and \(run(t+1,x)\) to accept when the step accepts or at least one child is accepted by \(run(t,-)\). Then (a) \(run(t,x)=true\) implies existence of a good witness; (b) if a good \(w\) fits \(x\) and \(r(x)\le t\), then \(run(t,x)=true\). Proof: induction on \(t\). Soundness is immediate for accepting states, and otherwise apply induction to an accepting child. For completeness, if not accepting choose the guaranteed child; at zero fuel this contradicts \(r(y)<r(x)\le0\); at positive fuel the child has rank at most \(t-1\), so induction applies.

Use \(r(D,F)=2d-|D|-|F|\) for in-budget states, suppress over-budget children, and let good mean a feasible global center within radius. The previous reasoning verifies the premises of Lemma 7 and proves correctness. The initial rank is \(2d\). Every in-budget child reduces the rank, and out-of-budget children are immediately rejected. The branching degree is at most \(b=\max(3,4d)\). There are at most \(1+b+\cdots+b^{2d+1}=O(b^{2d+1})\) nodes including immediately rejected children (indeed one can suppress those children and save a level). With indexed vertices, Boolean edge tables of size \(O(n^2)\) and adjacency lists, construction and testing of all inputs take \(O(kn+n^2+1)\) work per node. Enumerating the child list takes polynomial time in \(n\) and \(k\) since \(d\) can be capped at the number of adjacencies. Store a polynomial-size state per level, and stream a depth-first traversal. These bounds prove Theorem 1. Binary or incremental search in \(d\) gives an exact optimum; increasing \(d\) from zero until success yields \(d_*^{O(d_*)}\operatorname{poly}(n,k)\) time parameterized by the optimum \(d_*\). The first successful radius is optimal.

## 6. Literature, checks, and limitations

Gramm, *Consensus problems in computational biology: A fixed-parameter tractability perspective* (2003), §7.5 p.135, explicitly poses the radius parameterization of signed Breakpoint Center. [Thesis](https://d-nb.info/973911271/34). Gramm and Niedermeier, *Breakpoint medians and breakpoint phylogenies: A fixed-parameter approach*, Bioinformatics 18 suppl. 2 (2002), S128–S139, [doi:10.1093/bioinformatics/18.suppl_2.S128](https://doi.org/10.1093/bioinformatics/18.suppl_2.S128), concern the sum-of-distances objective. The radius is not the total cost when \(k\) is unbounded. Cunha, Sau and Souza, *On the parameterized complexity of the median and closest problems under some permutation metrics*, Algorithms for Molecular Biology 19, 24 (2024), [doi:10.1186/s13015-024-00269-z](https://doi.org/10.1186/s13015-024-00269-z), give FPT algorithms for other closest-permutation metrics but explicitly leave Breakpoint Closest in radius open in their conclusion; Corollary 5.3 rules out polynomial kernels for the unsigned problem under the standard assumption \(\mathrm{NP}\not\subseteq\mathrm{coNP/poly}\). Our branch rule uses differences of adjacency sets and explicitly repairs cycles, rather than a sequence of rearrangement operations, and does not imply a polynomial kernel. Searches using the names and radius parameterization found no subsequent solution; this is not a guarantee of priority. The catalogue, draft list, PR path map and PR searches for the exact question and problem names disclosed no earlier package on this question. No claim is made regarding the separate fixed-three-input hardness conjecture or other metrics.

The supplied scripts independently enumerate all signed orderings for each small gene count and compute an optimal radius by comparison with every feasible center. For \(n=1,2,3\), triples with the first input fixed by relabeling and sign flips are exhaustively checked, allowing repeats and all tested radii; deterministic sampled instances at \(n=4,5\) are also checked. All 7,353 signed decisions matched. The unsigned script uses exhaustive reference-fixed triples for \(n\le4\), sampled triples at \(n=5\), both adjacency conventions and all radii. All 2,601 decisions matched. Neither script is evidence for all input sizes; the preceding proof establishes the general theorem.

## 7. Lean alignment and review status

The Lean draft gives the exact general set and search statements used in the manuscript: Lemma 2 (diff_triangle), Lemma 3 (branch_count), Lemma 4 (conflict_branch), Lemma 6 (cycle_branch), and Lemma 7 (search_sound, search_complete). The cycle proof uses the same injection and the same two partitions; the search uses the same fuel recursion. The graph-to-certificate construction in Lemma 5, signed encoding/decoding, application of the abstract lemmas, and RAM operation count in Theorem 1 remain textual proofs. These are not assumed as axioms in Lean, but the entire graph algorithm is not formalized. The Lean code is a manually reviewed draft without proof placeholders in its Solution; it has not been compiled, audited by the kernel, or run through Comparator. Palomar Challenge and Solution are prepared for those checks, not represented as accepted submissions.
