# Sources for dewey2006.3

- Dewey et al., PLoS Computational Biology (2006), Discussion p. 0614,
  ask how to extend their polytope formulation and algorithms to multiple
  alignment. Their method uses Minkowski sums across independent
  anchor-delimited pieces of a pairwise alignment. The question follows
  a discussion of aligning 12 related genomes, and the paper supplies no
  requirement about a particular multiple-alignment objective or fixed
  number of rows. [Original paper](https://doi.org/10.1371/journal.pcbi.0020073)
- Fernández-Baca, Seppäläinen and Slutzki, Journal of Discrete Algorithms
  2 (2004), 271–287, are reference 8 in the original. Their §2.2 defines
  weighted sum-of-pairs using induced pair alignments that delete
  both-gap columns. Section 3.2, Theorem 10, reconstructs a diagram via
  optimal-scalar-score probes. Section 4.1, Theorems 11–15, bounds diagram
  size for multiple weighted sum-of-pairs objectives. Section 5 stresses
  that a single fixed-score exact solve may be prohibitive. This draft
  provides a cheaper fixed-score oracle for a graph class and characterizes
  when its hulls can be combined independently. [Published parametric multiple alignment](https://doi.org/10.1016/S1570-8667(03)00078-9)
- Gusfield's 1993 sum-of-pairs approximation and Wu et al. (2000) §3,
  p. 764, use the classical construction of a multiple alignment
  preserving chosen pair projections along a spanning tree. Our
  articulation-row argument extends this to aligned blocks and includes
  the converse for every split cycle. Tarjan (1972) supplies the
  depth-first algorithm for the block edge partition. [Gusfield](https://doi.org/10.1007/BF02460299), [Wu et al.](https://doi.org/10.1137/S009753979732253X), [Tarjan](https://doi.org/10.1137/0201010)
- Kececioglu and Starrett, RECOMB (2004), §3, use ordered partitions to
  preserve exact affine gap counts for merging alignments. The current
  solver uses one last-gap side for each scored pair in its local grid.
  The separator trace condition is in addition to the local affine state.
  Running intersection and exact agreement across joins have a general
  precedent in Beeri, Fagin, Maier and Yannakakis (1983), Theorem 3.4.
  The gluing proof here handles ordered alignment columns and projection.
  [Exact affine merging](https://doi.org/10.1145/974614.974626), [Join trees](https://doi.org/10.1145/2402.322389)

All-state GitHub searches for dewey2006.3 and for parametric multiple
alignment, block and polytope work found no earlier answer with this
factorization. The neighboring Shibuya PRs #941 and #969 cover affine
grid state, restricted parameter diagrams and near-optimal enumeration.
PR #591 covers the existing planar/support certification approach for
pairwise local alignment. PR #1464 uses sums of individually optimized
pairwise polytopes for corrected neighbor joining. Its distance-based
construction does not require the pairwise choices to be simultaneous
projections of a single multiple alignment. The cycle example here shows
why that distinction matters for a weighted sum-of-pairs objective.
