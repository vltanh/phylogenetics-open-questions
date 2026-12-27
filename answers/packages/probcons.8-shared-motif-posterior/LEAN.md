# Draft Lean and Palomar source

Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` are pinned. Lean and Comparator compilation were deferred. All nine Solution proofs remain unfinished. There are no placeholders in definitions or new project axioms.

- `PanelModel` uses normalized finite distributions for the shared prototype prior, the label-specific starts, and the conditional whole-word emissions. Different word and start supports can be represented through zero masses.
- The contraction targets give the likelihood ratio, exact joint placement posterior and sparse score bound. Further targets cover the likelihood ratio's mean, the word-only marginal ratio, and the strict power comparison.
- The finite example represents both unknown nuisance starts by their marginalized emission formula and exposes its exact power numbers. The scanner implementation and operation count, conditional calibration threshold and other constructions are discussed in the paper.

The Challenge, Solution, Comparator configuration, versioned metadata, paper and checks are included in the standalone archive.
