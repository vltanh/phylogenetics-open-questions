# Source and prior work

- Beiko and Hamilton (2006), Conclusion p. 12 and Methods pp. 13–15.
  The conclusion asks how the trails can help find shortest edit paths.
  Page 3 treats the rooted reference as unrooted and possibly
  multifurcating for split comparisons. Methods stop the search at
  split compatibility with the test tree. They describe the path of
  disrupted reference splits from a single move, the endpoint
  discussion, and constraints on candidate operations. Figure 8 gives
  a small example where two endpoints underestimate the shortest
  distance. Our gap result extends the endpoint comparison to an
  unbounded family. [Original paper](https://doi.org/10.1186/1471-2148-6-15)
- Bryant (2004), Lemma 5.1 and Theorem 5.2. For a fully resolved
  source and a nontrivial binary split, the radius required to reach
  some tree displaying that split equals the source character score
  minus one. Theorem 5.2 concerns a single specified split.
  [Publisher record](https://doi.org/10.1007/s00026-004-0200-z)
  [Author manuscript, p. 9](https://www.maths.otago.ac.nz/~dbryant/Papers/04NbhdSplits.pdf#page=9)
- Fischer and Kelk (2016), Theorem 3.8 and Corollary 3.12 in arXiv
  v1. The maximum difference in parsimony scores lower-bounds binary
  unrooted SPR distance, with the same inequality for every fixed
  character. Our fixed pool in the binary-target case gives a
  restricted version of this bound. [Publisher record](https://doi.org/10.1007/s00026-015-0298-1)
  [Author manuscript](https://arxiv.org/abs/1402.1553v1)
- Snyman, Fox and Bryant (2023), Definition 3, Proposition 4 and
  Corollary 5. Definition 3 allows separator vertices to include
  character terminals. Proposition 4 equates the hard score and
  vertex cut with edge- and vertex-disjoint path packings.
  Corollary 5 gives equality of the two cuts for binary trees and
  leaves as endpoints. These statements supply the duality used in
  the new refinement interval argument. [Publisher full text](https://doi.org/10.1007/s00285-023-01875-y)
- Whidden and Matsen (2019), progressive A* section (Section 7 in
  arXiv v3). This finds the SPR distance for a fixed target binary
  topology, using TBR-based and replug lower bounds. The draft's
  comparison is with the trail endpoint count.
  [Publisher record](https://doi.org/10.1109/TCBB.2018.2802911)
  [Author manuscript](https://arxiv.org/abs/1511.07529v3)

The repository audit checked the Beiko paper's four catalogue
records, adjacent SPR answers and all-state PR title and body
searches for the stable ID, `beiko2006`, `EEEP`, and
`trails of destruction`. The adjacent .1 and .2 records concern
fixed binary-target hardness and algorithms. The .4 record asks
an experimental question. The audit also checked all-state results
combining SPR with parsimony and results for soft polytomies. The
latter include a binary-refinement question for a reconciliation
model. No result in those searches stated the target refinement
interval or the trail-pool bound for that goal set.

The question package covers binary search states and a possibly
multifurcating goal, in the topology-only model. The one-edge
inequality also holds on allowed subsequences of the same move graph.
Handling unresolved search states, integrating the native EEEP
constraints and benchmarking the method on EEEP data remain open.
