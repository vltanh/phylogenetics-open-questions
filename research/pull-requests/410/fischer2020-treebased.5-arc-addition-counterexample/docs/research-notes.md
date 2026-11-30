# Rooted arc-addition: a full answer to Conjecture 6.6 (candidate)

Target: `fischer2020-treebased.5`.
Status: **Claimed**, mathematical argument reviewed but no kernel compilation performed.

## Source and exact conventions

M. Fischer and A. Francis, *How tree-based is my network? Proximity measures for unrooted phylogenetic networks*, Discrete Applied Mathematics 283 (2020), 98–114, DOI 10.1016/j.dam.2019.12.019. Author preprint https://arxiv.org/pdf/1906.06163v4, Section 6.2, Conjecture 6.6 (p.24 of preprint, p.113 of journal).

A rooted phylogenetic network is a finite acyclic digraph with one root, labelled leaves, and nonroot internal vertices either of indegree one and outdegree at least two or indegree at least two and outdegree one. Root outdegree is positive (our examples have at least two). Tree-basedness means existence of a spanning rooted arborescence with exactly the original leaf set (source Lemma 6.2). An arc addition subdivides two distinct arcs, with fresh vertices s,t, then adds s→t, and the resulting graph must remain acyclic. Repeated additions may subdivide earlier arcs. Leaves are unchanged. The source explicitly uses binary one-leaf networks in Figure 14, so the binary examples below are in scope.

Write ℓ(N) for the minimum number of unlabelled leaves in a spanning arborescence. Write e(N) for minimum number of arc additions making N tree-based on its original leaf set.

## Main result

1. Every rooted phylogenetic network N admits a tree-based arc-addition extension, with e(N) ≤ |V(N)|−2. Binary input stays binary.
2. ℓ(N) ≤ e(N).
3. For every n≥1 and m≥1 there is a rooted network N_{m,n} on exactly n labelled leaves with ℓ(N_{m,n})=1 and e(N_{m,n})=m+1. N_{m,1} is binary.

Thus Conjecture 6.6's existence assertion and lower bound hold, its upper bound e≤2ℓ is false, and no bound e≤f(ℓ) exists even for binary one-leaf networks. In fact e is unbounded with ℓ=1 at every prescribed leaf count.

## Ordered-antichain lower bound

Let A_1,…,A_q be antichains in the original reachability order, each containing more than n vertices, where n is the number of labelled leaves. Suppose every vertex of A_i reaches every vertex of A_j whenever i<j. Then e(N)≥q.

A support tree with n leaves has no antichain of size >n: choose a descendant leaf for each antichain vertex; the chosen leaves are distinct. Therefore every A_i must stop being an antichain before an extension is tree-based.

Subdivision preserves reachability between old vertices. In one arc addition, examine the graph after subdivision and before inserting s→t. If old incomparable u,v become comparable, some path giving this comparability uses s→t. Acyclicity ensures it uses that arc only once, so (in the pre-insertion graph) u reaches s and t reaches v, or the reverse orientation.

Suppose the same addition first destroys antichains A_i and A_j, i<j. Choose oriented newly comparable pairs u_i,v_i∈A_i and u_j,v_j∈A_j so that u_i→*s→t→*v_i and u_j→*s→t→*v_j. Before insertion, v_i→*u_j already holds. Consequently t→*v_i→*u_j→*s, so inserting s→t creates a directed cycle. Contradiction. Each addition destroys at most one of the original antichains. At least q additions are required.

This argument remains valid when later additions subdivide earlier added arcs: the argument concerns the first instant each antichain ceases to be an antichain, and original reachability is always preserved.

## Explicit family

Put w=n+1, use indices j=1,…,w and i=1,…,m. Vertices are root ρ; tree vertices t_{i,j}; reticulations r_{i,j}; one final reticulation z; and leaves x_1,…,x_n.

Arcs:

- ρ→t_{1,j} for every j.
- t_{i,j}→r_{i,k} for every i,j,k (a complete bipartite layer).
- r_{i,j}→t_{i+1,j} for i<m.
- r_{m,j}→x_j for j<n.
- r_{m,n}→z and r_{m,n+1}→z, then z→x_n.

All vertices have the required degrees; a layer ordering gives acyclicity. The size is 2m(n+1)+n+2 vertices. For n=1 there are 4m+3 vertices and 6m+3 arcs, and all internal degrees are binary.

The rail arborescence keeps ρ→t_{1,j}, the diagonal t_{i,j}→r_{i,j}, every interlayer rail arc, all leaf arcs, and r_{m,n}→z, but drops r_{m,n+1}→z. It has n labelled leaves and exactly one extra leaf r_{m,n+1}, hence ℓ≤1. Conversely the first layer has an antichain of n+1 vertices, so every spanning arborescence needs at least n+1 leaves; ℓ≥1.

For the e lower bound choose A_i={t_{i,1},…,t_{i,w}} for 1≤i≤m, and A_{m+1}={r_{m,1},…,r_{m,w}}. They are antichains, and all vertices of each earlier set reach all vertices of each later set. (Do not claim all R_i and T_i together are ordered: consecutive R_i,T_{i+1} are not.) Therefore e≥m+1.

## Exact m+1 augmentation

Only the two final rails a=n and b=n+1 are altered. Introduce fresh tail/head pairs s_i,h_i for 0≤i≤m.

- i=0: subdivide t_{1,a}→r_{1,b} with s_0 and ρ→t_{1,b} with h_0, and add s_0→h_0.
- For 1≤i<m: subdivide t_{i+1,a}→r_{i+1,b} with s_i and t_{i,b}→r_{i,b} with h_i, and add s_i→h_i.
- i=m: subdivide r_{m,a}→z with s_m and t_{m,b}→r_{m,b} with h_m, and add s_m→h_m.

All 2m+2 subdivided original arcs are distinct. A support tree consists of the unchanged n−1 ordinary rails from root to x_1,…,x_{n−1}, together with the following single special path:

ρ,t_{1,a},s_0,h_0,t_{1,b},
then for i=1,…,m−1 append
r_{i,a},t_{i+1,a},s_i,h_i,r_{i,b},t_{i+1,b},
then append r_{m,a},s_m,h_m,r_{m,b},z,x_n.

This path includes every original vertex in the two special rails and every new vertex exactly once. All consecutive pairs are arcs. The ordinary rails intersect it only at ρ, so the union is a spanning arborescence with n leaves.

For acyclicity, exhibit a topological order. At the beginning, list ρ, then t_{1,j} for j≠b with a last, then s_0,h_0,t_{1,b}. For each i<m, list r_{i,j} for j≠b, then t_{i+1,j} for j≠b with a last, then s_i,h_i,r_{i,b},t_{i+1,b}. Finally list r_{m,j} for j≠b with a last, s_m,h_m,r_{m,b},z, and the labelled leaves. Every original or added arc goes forward. Thus the augmentation is acyclic; any prefix of these additions is also legal. This proves e≤m+1.

The smallest family member refuting e≤2ℓ is m=2,n=1: 11 original vertices, ℓ=1, e=3. No assertion of globally smallest counterexample is made.

## General existence construction

Let N have h nonleaf vertices and n leaves. Take any topological order v_1,…,v_h of the nonleaf-induced subgraph (the root is first); put all leaves after them. For every consecutive pair v_i,v_{i+1} that is not already an arc, choose an outgoing arc v_i→w and an incoming arc p→v_{i+1}. Such arcs exist. Since the pair is consecutive in the nonleaf order and there is no direct arc, p is strictly before v_i and w is strictly after v_{i+1} (or is a labelled leaf). In particular the two chosen arcs are distinct.

Create a new tail s_i just after v_i on the chosen outgoing arc, a new head h_i just before v_{i+1} on the chosen incoming arc, and insert s_i→h_i. The intended total order has v_i,s_i,h_i,v_{i+1} at that gap. If an original arc is chosen once for its source and once for its target, its tail subdivision precedes its head subdivision because its endpoints are not consecutive. Consequently all subdivisions and new arcs are consistent with one acyclic total order. The resulting graph contains a directed path through every nonleaf original vertex and every subdivision vertex introduced so far, in the intended order. An original arc between consecutive nonleaf vertices was never selected for subdivision.

The last nonleaf v_h has at least one leaf child x. For each other labelled leaf y, subdivide the current last segment of the original edge into y with a new head h_y, put a new tail s_y along the edge v_h→x (with the new tails in any linear order), and add s_y→h_y. These additions are forward after all original nonleaves, hence legal. Extend the spanning chain along the spine to x, and branch at each s_y through h_y to y. This is a spanning support tree with exactly the original leaves. Count: at most h−1 gap additions and n−1 final additions, for |V|−2 overall.

This is an explicit polynomial-time algorithm; after a topological ordering and adjacency lookup, it takes linear time in the input and output size (hash table or sorted adjacency implementation details should be spelled out conservatively; O(|V||E|) is immediate without data structures).

## Lower bound ℓ≤e without hidden assumptions

For any rooted DAG, minimum vertex-disjoint directed path-cover number c equals ℓ+n: from a spanning arborescence with n+ℓ leaves, partition its vertices into n+ℓ paths; conversely extend any path cover to a spanning arborescence by giving each path's initial vertex except the root one incoming arc from an earlier path, possible by topological order. This does not create cycles or new leaves beyond path ends. Both inequalities follow.

For one arc addition N→N', take a minimum path cover of N'. If the new linking arc is used, delete it; this increases the number of paths by one. Now suppress the two subdivision vertices in the subdivided N: if both adjacent path arcs are present, shortcut them; if one or neither is present, delete the endpoint or singleton. The restriction remains a directed path cover of the old vertex set and never increases the number of paths. Thus c(N)≤c(N')+1, and since leaves are unchanged ℓ(N)≤ℓ(N')+1. Iterate to a tree-based extension to obtain ℓ(N)≤e(N).

## Current checks and literature search

Source read through its definitions, Lemma 6.2, Figure14 and Conjecture6.6. Searches run 2026-11-29/30: exact conjecture name, exact 'Conjecture 6.6' plus tree-based, article title plus conjecture edge, 'rooted edge-addition tree-based', and relevant 2018 path-cover and 2021 zig-zag papers. No prior resolution surfaced; MathDB lists the edge-addition conjecture as open, but this secondary status is not proof of novelty.

`family.py` is a stdlib-only concrete checker of validity, ℓ=1 witness, all ordered-antichain conditions, the explicit augmentation, its acyclicity at each addition, and the final support tree. It does not itself establish the universal proof.

Independent mathematical audit by the early_metrics agent checked the ordered-antichain lower bound (including subdivisions of prior linking arcs), family degree and reachability conditions, explicit upper-bound construction, path-cover identity, and lower bound. It found no mathematical gap; wording about current segments of previously subdivided original leaf edges was clarified. This is source review, not kernel verification.

Concrete checks completed: 120 family instances (m=1..20,n=1..6); generic construction on 50 family instances and the original paper Figure14; exhaustive all 144 legal one-addition choices and all 30,116 legal two-addition sequences for m=2,n=1, with zero tree-based outcomes before the exhibited third addition.
