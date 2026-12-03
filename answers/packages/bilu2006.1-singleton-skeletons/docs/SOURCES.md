# Source and prior work

- Bilu, Agarwal and Kolodny (2006), Definitions 1–2, the C1/C2
  conditions and Theorem 1, pp. 410–411, then Section 4.2 p. 417.
  Matched segments must be of equal length and position
  matches must be at the same relative offsets. A compressed
  column must be a clique. The Segment Matching Theorem gives
  the passage from the position lattice to the segment lattice.
  Section 4.2 proposes solving long segments first and
  completing the many singleton segments by region. Section
  5 gives the transitive special case with a unit reward per
  saved position step. We use that special case for the ratio
  and hardness examples.
  [Original paper](https://doi.org/10.1109/TCBB.2006.53)
- Kececioglu (1993), Definition 2 and pp. 113–115. Trace
  consistency uses acyclicity of the order on matched
  components, and the branch step uses strongly connected
  supercomponents of the current frontier. MSAS instead
  requires all pairs in a chosen column to be permitted.
  [Author copy](https://www2.cs.arizona.edu/~kece/Research/papers/K93a.pdf)
- Reinert et al. (1997), Theorem 1 pp. 242–243 and Section 5
  p. 248. Trace feasibility is characterized by mixed cycles,
  and the ordinary maximum-weight trace problem factors on
  strongly connected components. The draft applies this graph
  decomposition after fixing compressed long columns and
  uses independent class MSAS values to bound an exact
  mixed-cycle branching search.
  [Original paper](https://doi.org/10.1145/267521.267845)
- Myers et al. (1996), Section 3. The consistency test
  uses strongly connected components of a graph of hard
  order constraints and match constraints.
  [Publisher](https://doi.org/10.1089/cmb.1996.3.563)
  [Author copy](https://publications.mpi-cbg.de/Myers_1996_5472.pdf)
- Maier (1978) and Timkovsky (2008). Maier proves
  shortest common supersequence hardness. Timkovsky
  studies the length-two case via graph problems.
  The draft gives the special symmetric-edge
  vertex-cover identity and its exact realization under
  the shared MSAS anchor.
  [Maier](https://doi.org/10.1145/322063.322075)
  [Timkovsky](https://doi.org/10.1007/978-3-540-89097-3_25)

The catalogue and all-state PR searches used the stable ID,
`bilu2006`, `segment matching graph`, `MSAS`,
`singleton segments`, `singletons skeleton` and
`maximum weight trace`. The nearby [bilu2006.2](../../../../questions/bilu2006.2.json)
concerns experimental segment preprocessing. PR #943 studies
odd-cycle facets for the ordinary trace problem. PR #560
concerns approximation of maximum-weight trace by row count
and displacement. PR #930 refers to exact slice optimization
after positions are fixed in DCA/MSA. Those works concern
different objective models or cuts. The present package uses
optimization by segment length, preserves the whole-segment
clique objective, and accepts or corrects the proposed
long-only skeleton without forfeiting global exactness.
[PR #943](https://github.com/vltanh/phylogenetics-open-questions/pull/943)
[PR #560](https://github.com/vltanh/phylogenetics-open-questions/pull/560)
[PR #930](https://github.com/vltanh/phylogenetics-open-questions/pull/930)
