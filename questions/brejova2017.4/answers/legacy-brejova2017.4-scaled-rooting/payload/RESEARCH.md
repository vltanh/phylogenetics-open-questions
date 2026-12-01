# Research record: unknown-scale isometric rooting

**Target:** `brejova2017.4`. **Status: Claimed (solved).**

The 2017 paper asks for isometric reconciliation with a single unknown positive
gene-length multiplier when one or both trees are unrooted. The selected result
describes the whole feasible set of scale and root locations, permits repeated
gene-to-species labels and missing species, and gives an exact rational algorithm.

## Prior-work screen (29 November 2026)

- Brejová, Gafurov, Pardubská, Sabo and Vinař (2017),
  [DOI](https://doi.org/10.1186/s13015-017-0108-x), Definition 5 and Conclusions:
  corrected ancestor-preserving isometric reconciliation; unknown scaling solved
  only for two rooted inputs. This is the precise problem definition used here.
- Brejová and Královič (2020),
  [DOI](https://doi.org/10.3390/a13090225): fixed-scale root locations in linear time
  under their degree condition. The present work does not claim a new solution or
  improvement for that fixed-scale problem. Their root-depth offset representation
  and solution geometry are credited.
- Chládek (2019), *Algorithms for isometric gene tree reconciliation*,
  [master's thesis](https://www.dcs.fmph.uniba.sk/diplomovky/obhajene/getfile.php/diplomova_praca_chladek.pdf?fid=806&id=454&type=application/pdf),
  Chapters 2--3: linear programs with node-depth variables solve interval-length
  reconciliation, including enumeration of root-edge pairs. The Conclusion suggests
  adding a global scale. We do not claim the general idea of using linear programming
  or enumerating root-edge pairs. The contribution is the exact elimination to at
  most three scalar variables, a root-independent pairwise dilation threshold, and
  a complete explicit root/scale certificate with cubic arithmetic cost.

GitHub searches for `brejova2017` and `isometric` in this repository returned no
existing question package or PR at selection. Primary-source searches used
`"isometric reconciliation" "scaling" unrooted`,
`"isometric reconciliation" "scaling factor"` and the original title with
later-year terms. The 2019 thesis and the full 2020 article were checked. This is a
bounded literature audit, not a guarantee about unindexed or unpublished work.

## Mathematical route

For prescribed gene and species roots q,r and scale alpha>0, write h_i for the
gene root-to-leaf distances and s_i for the species root-to-mapped-leaf distances.
The criterion is:

1. alpha*h_i-s_i is the same signed constant for every gene leaf i;
2. every mapped species-leaf distance is at most alpha times the corresponding
   gene-leaf distance.

The first condition alone is insufficient (the issue in the original 2008
definition); the second controls all common ancestors. In leaf-ray coordinates,
both conditions imply target meet >= alpha*source meet - offset. The map on every
gene ray is [i,t] -> [mu(i), alpha*t-offset]. Thus it is well defined, respects
ancestor relations and preserves scaled lengths on every ancestor path. Conversely,
any reconciliation gives this map and both conditions.

For roots in specified edges with coordinates x,y, root-to-leaf distances are
affine with slopes +/-1. Substituting z=alpha*x makes all offset equalities linear
in (alpha,z,y). Pair inequalities reduce to the one global lower bound on alpha.
Root vertices and open edge interiors are separate charts, excluding forbidden
leaf roots without losing internal-vertex solutions. Streaming elimination retains
at most three equalities; every cell has a constant number of inequalities.

## Other routes screened in this round

The obvious `qr-star.7` construction (classify all quintets, extract rooted triples,
run published BUILD) and adaptive ordinal-query reconstruction were not packaged:
the assembly ideas already exist, and no additional substantive result was found.
Fixed-scale isometric rooting was also excluded after finding the 2020 paper.

## Completion and remaining scope

The complete criterion, unique affine map, finite stem bound, strict ancestry,
exact dilation threshold and chart equivalence are now written in Lean source
and independently reviewed. Independent graph checks and the paper are complete;
the interface contains 13 synchronized targets. No Lean compilation was performed.
General independently uncertain edge lengths and minimizing duplication/loss counts
are outside the selected global-scale question.
