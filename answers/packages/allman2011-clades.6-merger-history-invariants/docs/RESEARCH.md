# Source and research record

## Selection

Question `allman2011-clades.6`, from 2011, was selected after screening main at `0960bcc7ac47dc7e28b8be676aaefecac5665507`, existing PR metadata through #104 and prior-session notes. No attempt at this exact question was found. The `.1`, `.2`, `.4`, and `.8` clade questions already had work and were excluded. PR #25's finite exchangeable-merger shared-clade gap is different from the count-history linear-invariant criterion here. PR #54's polynomial charts/full quintet ideals are not reproduced.

## Source fidelity

- ADR journal article: https://doi.org/10.1016/j.jtbi.2011.08.006
- Author PDF: https://jarhodesuaf.github.io/papers/YJTBI6577Clades.pdf
- Preprint: https://arxiv.org/abs/1103.0375
- Source question: `source-question.json`.

Appendix B's six extra homogeneous relations are reproduced as existing equations. The second balanced-five relation uses **22 p(AC)**, not a square; a superscript 2 in a preprint/OCR rendering would destroy linearity, and does not pass the literal-history check. The publisher's formula and independent computation support the linear term.

Primary-literature searches for “additional linear invariants” with clade/coalescent, “clade invariants” with construction/martingale/spectral, and later clade papers found no published answer supplying this exact sibling-cherry fan family. Generic linear-invariant semigroup/spectral methods predate this work, and neither their principle nor the classical probability formulas is claimed new. This search is a novelty screen, not an exhaustive priority certification.

## Established and parked routes

1. Conditioned the balanced quartet relation on the two cherry collapses. Only one-sided collapse contributes, and a three-lineage first-pair argument cancels it.
2. Extended to a common stem plus `m` singleton root outgroups. The asymmetric contrasts use only designated-pair/triple root probabilities. One/two stem mergers both give the same `(2/3,1/3,0)` contrast vector. This yields the explicit arbitrary-m family and the exact two-parameter projection.
3. Tried replacing singleton outgroups by arbitrary resolved external subtrees. Conditioning then changes the number of entering outside blocks; the coefficient ratio generally changes with that count. The fixed-m formula must not be asserted for arbitrary binary resolutions. No such broader theorem is claimed.
4. Observed that the six published small-tree extra relations vanish separately under every feasible deterministic edge-count history. Verified by two different literal representations.
5. Proved concrete count-polynomial independence and adaptive postorder completeness, including the physical rational open cube. Earlier descendant histories must be fixed before using independence at the next branch. A generic raw-species compiler is deliberately not disguised as part of this theorem.
6. The `.7` higher-degree question was not selected; no result or attempt on the full higher-degree ideal is included.

## Remaining work

- Formalize a generic raw species-tree-to-postorder compiler, including exact uniform ranked-history conditioning and the continuous-time MSC interpretation.
- Formalize the all-size raw-forest-to-seven-row fan-table equivalence. The finite conditioning algebra and scalar root recurrences are compiled and kernel-checked.
- Find a closed combinatorial basis for arbitrary binary species topologies; an exhaustive kernel computation is not that basis.
- Extend the explicit family through nontrivial external resolutions, or characterize exactly which external configurations preserve it.
- Establish useful inference procedures and error behavior for empirical clade frequencies.

Integration review (December 1, 2026) read the original Appendix B on p. 105 directly and replayed the pinned build, all 30 targets, both kernels and the 389-declaration audit. The literal source requests constructions for the extra small-tree relations; it does not require an arbitrary-binary basis. The package gives finite computational certificates for all six, but a direct structural explanation only for the balanced-quartet and pseudocaterpillar cases. It therefore remains **Partial**, and PR 125 stays open. The absent generic Lean interpretation bridges are documented mechanization limits rather than independent reasons for this mathematical status. No complete literature solution was verified in this review; prior ingredients and the six source equations are credited without calling the entire question Solved.
