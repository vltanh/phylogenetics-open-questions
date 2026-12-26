## Claimed: finite reduction for Pachter–Speyer optimal graph realization

Question: `pachter2004-reconstructing.1` (2004 generalized Hakimi–Yau problem).

This question permits arbitrarily many hidden graph vertices. The directory
proves a witness transport theorem: protect the branch sites of one optimal
Steiner connector per demand, then apply the published pairwise sparsifier.
With `s = |X| + sum_A (|A|−2)`, another realization has at most `s+s^4` vertices,
preserves every requested Steiner weight, and has no greater total edge length.
The paper explains exact rational optimization by a finite collection of LPs
and polynomial certificate verification for the original repeated-argument
input. A small exact-rational enumerator is included.

### Prior work and scope

The audit searched all 285 PRs, the current tree and the saved inventory of 120
remote branches; no previous approach to this exact question was found.

**Already answered in literature:** pairwise (`m=2`) optimal-realization
existence/boundedness and hardness, the pairwise fourth-power sparsifier, and
the exact Steiner dynamic program. These are explicitly credited to the
original literature, including KNZ2014, Althöfer1988 and Dreyfus–Wagner1971.
Related graphlike multiweight recognition results were inspected and their
different vertex-set/data conventions are recorded.

**Claimed extension:** the general Steiner-family transport and finite bound.
The input in Pachter–Speyer Problem 2 is `X^m` with repeated arguments; the
variable-order certificate claim uses its full-through-order explicit table.
This PR does not claim fixed-`m≥3` hardness or practical polynomial-time
reconstruction. The sharper path-union checkpoint is marked Partial and is
excluded from the paper's formal theorem claims.

### Formalization and checks

- Draft paper/PDF and Lean source follow the Fischer reference directory layout.
- The Lean theorem proves literal recursive-tree counts and both preservation
  inequalities. The published pairwise graph theorem is a visible parameter,
  with no Steiner-preservation assumption hidden in that interface.
- Independent Challenge definitions and four matching Solution targets,
  Comparator config, formalization metadata, future axiom audit and source
  archive are included.
- **Source reviewed, uncompiled:** no Lean, kernel, Comparator, NanoDa or Palomar
  execution/submission is claimed. The library/Solution have zero placeholders;
  the Challenge has four intentional target holes.
- The graph representation and LP/NP applications have explicit formal-scope
  boundaries; this is not an end-to-end Lean proof of NP-completeness.
- Exact-rational checks covered 2,376 graphs and 34,224 demanded values; an
  independent Steiner DP agreed with exhaustive connector search. Six exact LP
  fixtures check rationality, hidden sites and infeasibility. Static package
  checks and rendered PDF review are recorded.

Only this question's directory is added. No catalogue status is changed.
