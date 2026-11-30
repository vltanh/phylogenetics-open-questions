# Selection and prior-work audit

Audit date: 29 November 2026 (America/Chicago). Repository snapshot:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Scope and search method

The exact catalogue family **Phylogenetic invariants and Fourier methods** contains
130 rows, of which 106 are theoretical. Selection used the catalogue statements,
the main tree and its 151-commit history, 307 remote branch names, and an all-state
GitHub search returning 286 pull requests. Both titles and bodies were searched.
Exact question IDs were supplemented by author names and mathematical keywords:
one older batch PR omitted its question IDs in the machine-readable form used by
the first search.

Primary papers and later work were checked for the final candidates. The
question-specific prior-work notes give the mathematical scope of these sources.
The audit is a dated selection record, not a claim to have reviewed every paper
associated with all 106 theoretical rows.

## Priorities

1. **casanellas2011.1:** the radicality of sums of compatible edge ideals.
   An explicit answer for multiplicity-free state representations addresses every
   tree and every compatible split subsystem. This includes regular finite
   abelian actions, JC69 and K2P. The proof proceeds through vertex-table fibres
   and edge swaps in a basis adapted to the compatible split tree. Equivariant
   models with repeated irreducible state summands remain outside this scope.
   Toric fibre products and binomial-kernel results are credited background, not
   claimed as new commutative algebra.
2. **cummings2024.5:** Gorensteinness when a five-sunlet's special port is glued.
   The source's unequal canonical shifts suggest a concrete obstruction. The
   proposed result uses the canonical Hilbert series, so it does not infer failure
   of Gorensteinness merely from a degeneration. The manuscript states exactly
   which block assemblies are classified.

These targets have no matching earlier question directory, main-history entry,
or PR in the audited snapshot. The newer sunlet question was selected after the
older, plausible candidates below were excluded or parked.
Immediately before packaging, all-state PR searches for both source identifiers,
"edge ideals", and "Gorenstein" again found no matching prior PR.

## Existing repository work excluded

| Question | Earlier work |
| --- | --- |
| szekely1993.1 | [PR 101](https://github.com/vltanh/phylogenetics-open-questions/pull/101): canonical invariant independence |
| fu1992-construction.1 | [PR 235](https://github.com/vltanh/phylogenetics-open-questions/pull/235): linear invariant counts |
| ferretti1995.3 | [PR 195](https://github.com/vltanh/phylogenetics-open-questions/pull/195): asymmetric quartet correction |
| sturmfels2005.4 | [PR 91](https://github.com/vltanh/phylogenetics-open-questions/pull/91): K2P labelings and fibres |
| eriksson2004.3 | [PR 104](https://github.com/vltanh/phylogenetics-open-questions/pull/104): path cubic generators |
| eriksson2004.4 | [PR 41](https://github.com/vltanh/phylogenetics-open-questions/pull/41): broom degree bounds, in a batch PR |
| eriksson2004.5 | [PR 204](https://github.com/vltanh/phylogenetics-open-questions/pull/204): binary Viterbi polytopes |
| eriksson2004.6 | [PR 217](https://github.com/vltanh/phylogenetics-open-questions/pull/217): homogeneous subdivisions |

## Literature answers and boundaries

- The four-state extension requested in **hendy1989.2** has a published answer:
  Szekely, Erdos, Steel and Penny, *A Fourier inversion formula for evolutionary
  trees*, Applied Mathematics Letters 6(2), 13-16 (1993),
  [doi:10.1016/0893-9659(93)90004-7](https://doi.org/10.1016/0893-9659(93)90004-7).
  The introduction explicitly identifies the earlier request for a four-state
  generalization. Hendy and Snir later provide a direct path-set proof for K3ST,
  [doi:10.1109/TCBB.2007.70227](https://doi.org/10.1109/TCBB.2007.70227).
  No new solution is claimed here.
- For compatible **ordinary** tree tensor-network rank ideals, Hosten,
  Chakrabarty Paul, Schmidt and Skurt, *Equations of Tree Tensor Network
  Varieties*, [arXiv:2608.19071](https://arxiv.org/abs/2608.19071), Theorem 1.1,
  proves that the flattening minors generate the prime ideal. This is prior work
  relevant to the trivial-symmetry case of casanellas2011.1. It must not be
  presented as a new result of this round.
- The affine Pfaffian description of CFN sunlets does not by itself settle the
  homogeneous quadratic-generation conjecture: passing back to the homogeneous
  coordinates involves saturation. That route was not represented as a closure.

## Parked homogeneous-model routes

The primary source is Eriksson, *Toric ideals of homogeneous phylogenetic models*,
[arXiv:math/0401175](https://arxiv.org/abs/math/0401175).
No new theorem was established for eriksson2004.1, .2 or .7.

Exploratory exact cubic-fibre checks on full d-ary ladders with
`(d,h) = (3,3), (3,4), (4,3), (5,3), (2,6), (3,5)` and `n = dh+1 <= 16`
found no disconnected cubic fibre. For the seven-vertex balanced and caterpillar
binary trees, the examined Hilbert coefficients through degree nine gave no
negative coefficient in the reciprocal of `H(-t)`. The balanced tree's
zero-transition face passed the tested quadratic-standard-monomial constraints
through degree four. These observations do not prove quadratic generation or
existence of a quadratic Groebner basis. They are recorded only to prevent the
same small search from being mistaken for a fresh route in a later session.

The hidden-star specialization of eriksson2004.7 is already classical secant
rational-normal-curve theory. It was not repackaged as a new general solution.
The explicit ferretti1995.2 syzygy route received only an initial source search;
no mathematical progress is claimed for it.
