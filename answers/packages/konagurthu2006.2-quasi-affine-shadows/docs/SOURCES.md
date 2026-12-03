# Source and prior work

- Konagurthu and Stuckey (2006), Theorems 4.1 and 5.1, Equation
  (4), and Sections 8–9, pp. 680, 683–684. Their final method
  computes a global optimal sum-of-pairs alignment by increasing
  projection dimension. UPGMA is used to construct a feasible
  incumbent. The final search is unrestricted by the guide tree.
  Equation (4) gives the quasi-affine score bound. The authors
  identify score-sensitive all-gap projections, incompatible
  histories when joining paths through a cell, and computational
  cost as implementation obstacles.
  [Original paper](https://doi.org/10.1089/cmb.2006.13.668)
- Altschul (1989), Table 2 and pp. 304–305. Assigning a new
  opening after a double gap is what lets the immediately previous
  edge determine the next opening. He describes Carrillo–Lipman
  pruning, data-dependent savings and a square-in-mask-count
  per-cell transition cost. The draft exploits the shared
  structure among those mask pairs.
  [Original gap convention](https://doi.org/10.1016/S0022-5193(89)80196-1)
- Gupta, Kececioglu and Schäffer (1995), affine-gap section
  pp. 465–468 and Figures 3–4. MSA uses the previous-edge
  history and explains why a single prefix score is insufficient.
  [Source](https://doi.org/10.1089/cmb.1995.2.459)
- Reinert, Stoye and Will (2000), pp. 809–811 and Figure 1.
  OMA defines the adjacent-edge rule, checks exact quasi-natural
  optima by A*, and uses suffix bounds. Their example distinguishes
  natural from quasi-natural opening counts. The cost expressed
  as an extension plus an extra opening equals their gap-initiating
  charge for the first symbol and the extension charge thereafter.
  [Publisher](https://doi.org/10.1093/bioinformatics/16.9.808)
  [Full text](https://noah.nrw/ubbihs/download/pdf/5105262)
- Schrödl (2005), p. 597 n. 1 and Sections 6.1 and 7.3.
  Iterative-deepening dynamic programming uses affine projected
  tables and a symmetric gap-opening charge. This is closely
  related exact-search work.
  [Paper](https://doi.org/10.1613/jair.1534)

The all-state PR audit looked for the stable ID, `konagurthu2006`,
`quasi-affine`, `quasi-natural`, and Carrillo–Lipman. PR #553
records the published higher-dimensional bound and a separate
linear-cost ternary-region result. PR #586 concerns exact
natural-affine history dominance. PR #1048 gives a conditioned
triplet suffix bound for quasi-natural A* and a space tradeoff
for triplet tables. PR #998 parallelizes the final OMA A* phase
using conditioned pair suffix bounds. PR #930 gives the published
DCA/MSA hybrid. PR #140 concerns survivor counts for natural
gap histories. The current contribution is the iterative
labelled shadow for arbitrary subset dimensions with the
two-pass partial-assignment transition evaluation. No matching
algorithm was located in the checked records and papers.
[PR #553](https://github.com/vltanh/phylogenetics-open-questions/pull/553)
[PR #586](https://github.com/vltanh/phylogenetics-open-questions/pull/586)
[PR #1048](https://github.com/vltanh/phylogenetics-open-questions/pull/1048)
[PR #998](https://github.com/vltanh/phylogenetics-open-questions/pull/998)
[PR #930](https://github.com/vltanh/phylogenetics-open-questions/pull/930)
[PR #140](https://github.com/vltanh/phylogenetics-open-questions/pull/140)

The method covers the exact quasi-affine objective in the source.
The separate [konagurthu2006.5](../../../../questions/konagurthu2006.5.json)
asks about divide and conquer. Natural-affine histories and
comparative runtime on large inputs are also outside the
present result.
