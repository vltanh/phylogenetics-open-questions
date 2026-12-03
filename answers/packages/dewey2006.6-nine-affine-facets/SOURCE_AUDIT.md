# Sources for dewey2006.6

- Dewey et al. (2006), Introduction pp. 0606–0607, give the all-path
  alignment count for a length-61 by length-60 pair. It equals the
  unrestricted Delannoy count, which allows adjacent opposite gaps.
  The affine scoring model in p. 0608 counts all spaces and maximal
  gap runs in each aligned row. Table 4, p. 0611 reports average facet
  counts for the sampled 2D through 5D polytopes, with a mean total
  sequence length of 82.7. The Discussion p. 0614 asks for combinatorial
  structure. This draft gives an exact family's entire intrinsic
  facet set without scalar score queries. [Original paper](https://doi.org/10.1371/journal.pcbi.0020073)
- Pachter and Sturmfels (2004), Example 2 and Fig. 3, describe Newton
  polytopes and their normal fans. Fernández-Baca, Seppäläinen and
  Slutzki (2004), §§3.1–3.2, bound parametric diagram size and reconstruct
  it by score evaluation. Their results concern broad worst-case
  bounds or construction from general oracles. The present formulas
  identify a constant set of witnesses in the native affine model.
  [Parametric inference](https://doi.org/10.1073/pnas.0406010101), [Parametric multiple alignment](https://doi.org/10.1016/S1570-8667(03)00078-9)
- Vinzant (2009), Theorem 2, p. 3342, and §3.5, p. 3345, gives
  the sharp-order two-dimensional lower bound for binary strings.
  Her spaces parameter counts gaps in one row of an equal-length
  input pair, which is half of Dewey's total spaces. The restricted
  score directions used for the lower bound also expose vertices of
  the unrestricted projected polygon. The draft transfers this
  lower bound to affine facet growth by projection and Euler's
  formula, while deriving a constant bound in the one-exception
  class. [Vinzant paper](https://doi.org/10.1016/j.dam.2009.06.028), [Author copies](https://arxiv.org/abs/0807.0051)
- Polyhedral branch-and-cut on alignment incidence variables studies
  a different polytope from Dewey's projected mismatch, space and
  run counts. Adjacency or facet classes in the incidence model
  need not remain facets after projection. [Polyhedral sequence alignment](https://doi.org/10.1016/S0166-218X(00)00194-3)

All-state searches for dewey2006.6, alignment-polytope facets and
Vinzant found no earlier package for the single-exception class.
Adjacent PR #941 adds exact affine parametric diagrams and approximate
path enumeration, PR #969 considers suboptimal path regions, and
PR #943 studies trace incidence facets. The draft for dewey2006.3 uses
scored-pair graph blocks to factor a multiple-alignment summary hull.
Here the graph has two rows and one scored pair, so the block criterion
does not determine these facets.
