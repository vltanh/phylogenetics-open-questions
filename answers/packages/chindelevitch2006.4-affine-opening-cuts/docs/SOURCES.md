# Source and prior-work audit

- Chindelevitch, Li, Blais and Blanchette, § 10, p. 735, ask whether the
  especially regular 0–1 ILP can be solved faster. Section 6, pp. 729–730
  and Table 1, repeats 3-CNF constraints per edge and per column with a
  one-column memory. Directional flags V persist across neutral columns
  and reset at a common-presence anchor. W marks each first charged
  direction. The displayed objective assigns slopes to U and opening
  weights to W. Section 3, Definitions 1–4, supplies the admissibility
  and anchor-delimited event semantics. The present solver uses the
  Boolean clauses and objective, consistent with the Table 1 audit
  in #1296. [Original paper](https://doi.org/10.1142/S0219720006002168)
- The repository and all-state PR searches for the paper and stable ID
  found separate contributions. #1289 records the existing unit-cost
  forced-root algorithm. #1296 gives fractional relaxation guarantees.
  #1354 uses live flags at alignment cuts and proves the connected
  trimming lemma used here. The new solver falls back on guessing
  optional bits in a cover of vertices of the phylogeny and then uses
  graph cuts. It can handle a case with many live flags in one original
  dependency component.
  [#1289](https://github.com/vltanh/phylogenetics-open-questions/pull/1289),
  [#1296](https://github.com/vltanh/phylogenetics-open-questions/pull/1296)
  and [#1354](https://github.com/vltanh/phylogenetics-open-questions/pull/1354)
- Moutet, Rivals and Pardi, Definitions 3–6 and Theorems 1–3, give
  exact unit-cost deletion-only solvers, including a representation
  of all optima. Section 7 explains a rerooting when a vertex lies in
  the hull in all nonempty columns. Section 8 and Supplement § 5 extend
  to edge-dependent opening costs for deletions and leave the affine
  case open in general. The present cover branches on endpoint
  profiles and supports full affine costs, with one optimum as output.
  [Published deletion-only result](https://doi.org/10.1371/journal.pcbi.1012585)
  and [supplementary text](https://doi.org/10.1371/journal.pcbi.1012585.s001)
- Tule et al.'s MIP-Indel constraints (2)–(3) restrict ancestral
  profiles to paths in a partial ordered alignment graph. Constraints
  (4)–(8) count differences and sequences of differences at neighboring
  sites, including directional reversals. A shared-absence column can
  therefore interrupt an event. The original Chindelevitch objective
  allows one directional event to span such columns until a shared
  presence. Moutet et al., § 8, give a direct comparison.
  [Published MIP-Indel paper](https://doi.org/10.1093/bioinformatics/btae254)
  and [author preprint](https://doi.org/10.1101/2024.01.24.577130)
- Kolmogorov and Zabih, Theorem 4.1 and § 7, give the graph representation
  of binary submodular functions and its relation to auxiliary variables.
  The present construction shows which anchor-delimited opening factors
  reduce to these cut terms, with a witness against extending this
  reduction to all affine instances.
  [Graph-cut paper](https://doi.org/10.1109/TPAMI.2004.1262177)
