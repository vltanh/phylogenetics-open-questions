# Exact edge-μ medians of rooted level-one networks

[Wicke et al.](../../../questions/wicke2026.2.json) ask for consensus based on an aggregate network dissimilarity. An exact weighted edge-μ median can be found over all simple rooted binary level-one networks on the common labels, including nested cycles, root galls and triangles. The search chooses the tree of blobs, hybrid exits and side orders jointly. It uses O(4^n K³) row combinations and O(3^n K²) stored rows, where K is one plus the number of distinct input vectors times a bound on their coordinate bit length. Ordinary multifurcations outside cycles are optional.

The [joint optimizer](code/joint.py) returns a graph and the minimum weighted distance. Its inputs are pairs of a [rooted graph](code/edge_mu.py) and a rational weight. Labels must agree, weights must be nonnegative and their sum must be positive. The graph may have reticulations of higher indegree than the candidate. Set `multifurcations=True` to allow ordinary multifurcations outside cycles.

For prescribed blobs and hybrid exits, [Scaffold.median](code/edge_mu.py) splits the problem by blob. A nested example in the [paper](docs/paper.pdf) shows how a change of hybrid exit can alter the preferred order elsewhere.

The rooted dissimilarity uses the tagged multiset of Maxfield, Xu and Ané. Lean proves the tagged-vector uniqueness lemma, loss identities, subset recurrence for optimal chain values, exact compression and optimality for finite search plans, and a per-support state bound. The paper derives the network decomposition, the exhaustive plan and the time and space bounds. Semi-directed root uncertainty lies outside this result.

[TeX](docs/paper.tex) · [Source and scope](RESEARCH_NOTE.md) · [Proof map](docs/FORMALIZATION.md) · [Reproduction](VERIFICATION.md) · [Comparator](lean/palomar/EdgeMuConsensus/comparator.json) · [Source archive](palomar-source.zip)
