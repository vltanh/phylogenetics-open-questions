# All-MST contact factorization (companion mathematical proof)

## Theorem (all finite positive tree metrics)

Use the notation of the paper. Call a point p a contact if it is the midpoint of at least one possible MST edge. Put r(p) = min_{z in S} d(p,z) > 0. Let N(p) be the taxa at distance r(p), partitioned by the components of the realizing tree minus p. Write k(p) for the number of nonempty groups and m_i(p) for their sizes.

At each contact independently, choose a labelled spanning tree of the k(p) direction groups. For each edge of this local tree, choose its two endpoints independently from the indicated groups. The union of all chosen taxon edges is an MST; every MST arises uniquely in this way.

Consequently the exact number is

    product_p [ (product_i m_i(p)) (sum_i m_i(p))^(k(p)-2) ].

The empty product gives 1 for a singleton taxon set. The common MST weight is sum_p 2r(p)(k(p)-1). No general-position hypothesis is used.

## Proof

By the midpoint criterion every possible edge has a unique contact and connects distinct active direction groups. Conversely any pair from distinct active groups has midpoint p, distance 2r(p), and is a possible edge.

Fix an arbitrary MST M. Its path between taxa a,b has no edge heavier than d(a,b): otherwise adding ab and removing such an edge would improve M. Active taxa in a single direction have mutual distance strictly less than 2r(p), by Lemma 4. The M-path between them therefore uses strictly shorter edges and cannot cross p: every edge whose geometric path passes through p has length at least 2r(p). Since no taxon lies at p, this path lies entirely within that direction, in the sense that all its vertices lie in the same component of the geometric tree minus p.

For two active taxa in distinct directions the M-path uses edges of weight at most 2r(p). Every transition between directions must use an edge of weight exactly 2r(p), with both endpoints active and midpoint p. Hence the edges of M assigned to p form a connected multigraph on the active groups. (Nonactive directions cannot occur on such a path, since entering one would require a crossing edge with an active endpoint in it.) A cycle in this multigraph, including a pair of parallel edges, would lift to a cycle in M: join consecutive crossing endpoints within each direction by the just-established shorter M-path. These within-direction paths for different groups are disjoint and do not contain crossing edges. Thus the local multigraph is a tree, contributing k(p)-1 edges. In particular sum_p(k(p)-1)=|S|-1, and the weight formula follows.

Conversely make arbitrary local choices and call their union E. Choose one reference MST M. Induct over the increasing distinct weights of M-edges to prove that every pair of endpoints of an M-edge is connected by E. For an edge xy of weight w at contact p, follow the chosen local tree of groups from the group of x to the group of y. Travel between the actual chosen endpoints within each group by the reference M-path between active taxa. Every edge of each such path has weight strictly below w and can already be replaced by an E-walk by induction. Cross the groups along the chosen edges of E. This connects x and y in E, including the base case (a nontrivial within-group path of smaller weight would contradict minimality of the first weight). Therefore E connects all taxa. Distinct contacts contribute disjoint edge sets and there are exactly |S|-1 chosen edges. E is a spanning tree with the same weight as M and is an MST. Each edge recovers its unique midpoint and its two directions, so the representation is unique.

For k groups, a fixed labelled group tree has product_i m_i^deg(i) possible endpoint assignments. By the Prüfer bijection, the weighted sum over group trees is (product_i m_i)(sum_i m_i)^(k-2), valid also for k=2 (empty Prüfer word). Multiplying over contacts proves the formula.

## Algorithms

A distance-matrix implementation finds possible pairs by the weak local certificate. For each possible pair xy of weight w compute the profile q_z = 2 max(d(x,z),d(y,z))-w = 2d(p,z). Group by (w,profile). Distinct contacts cannot have equal profiles: if p differs from q, the two labelled endpoints witnessing p's contact lie in different directions; choose one on the side of p away from q. Its path to q goes through p, so its two distances differ. The active set is {z:q_z=w}; group it by d(a,b)<w. Contacts, classes, and count are thus obtainable in polynomial time (O(n^3) arithmetic for generating all profiles, plus polynomial grouping and exact integer arithmetic). This works without reconstruction of the realizing tree. The number of contacts is at most n-1 by the edge-count identity.

If the geometric tree is given, contract redundant unlabelled degree-two vertices and prune unlabelled dead ends. There are O(n) vertices and edges. Each open edge of length L has at most one contact: if a and b are the nearest label distances from its left and right endpoints on their respective sides, the only candidate is distance (b+L-a)/2 from the left endpoint, retained only if strictly interior. At each vertex compute its nearest sites and direction classes, retaining it when at least two directions are active. A label at the vertex gives radius zero and no contact. This also provides a direct polynomial-time construction without pair enumeration.

To sample an exactly uniform MST, independently at each contact choose a length k-2 Prüfer word of groups, every symbol drawn with probability m_i/sum_j m_j. Decode it to a group tree and independently draw a uniform taxon from each endpoint group for every edge. The probability of any particular local realized tree is 1/[(product_i m_i)(sum_i m_i)^(k-2)], since the group tree probability is proportional to product_i m_i^(deg(i)-1). Independence and the unique decomposition give uniformity on the global MST set.

## Scope

This is an unrestricted finite-tree theorem, not a bounded-size enumeration claim. The seven numerical results in the main paper are expressed in Lean. The graph lifting, Prüfer enumeration, geometric direction interpretation, polynomial algorithm analysis and uniform sampler above are ordinary mathematical proofs, not claimed to be Lean-formalized. They strengthen the original open-ended question. Novelty relative to the inaccessible original article is provisional.

## Linear-arithmetic implementation (strengthening)

When the realizing tree is given, no pairwise distance matrix or sorting is needed. The main paper now proves an O(N+n) arithmetic-operation and storage bound, where N is the number of vertices and n the number of taxa. Two tree traversals propagate the nearest-distance, tied count, and representative summaries for both sides of each edge. Prefix/suffix combinations avoid quadratic work at high-degree vertices. Interior contacts require only the inequality 0 < ell+b-a < 2ell; their twice-radius is ell+a+b. At vertices emit tied positive nearest directions. The sum of local (k-1) is n-1, bounding the total emitted summaries by 2(n-1). Apply the count and weight formulas and choose a local star of representatives to construct one MST. This bound counts arithmetic operations, not the bit complexity of exact integers. See checks/linear_contacts.py and checks/verify_reroot.py (205 exhaustive small-tree checks, plus singleton and dead branch checks).
