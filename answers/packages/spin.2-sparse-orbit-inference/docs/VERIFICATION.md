# Integration verification

The pinned full build, all 31 original target axiom audits and both Lean and NanoDa Comparator kernels pass. The complete audit in `lean/scripts/FullAudit.lean` covers 512 library and independent Solution declarations, finding only `propext`, `Quot.sound` and `Classical.choice`.

All 66 original theorem headers are preserved, with only the intended `n` made explicit in `totalVariation_to_uniform`. `Defs.lean`, `SelectorDefs.lean` and the comparator configuration are byte-identical to the original PR. Proof repairs make finite-product and count-sum rewrites explicit, supply finite-function/test arguments and finite-set witnesses, and use nonnegative multiplication directly in strict-inequality arguments. The independent Solution replays the same complete proofs against its literal copied definitions. Challenge retains the same module/section scopes and 35 supporting proofs, replacing only the 31 configured target proofs with intentional holes. No equality between recursive model copies or desired probability conclusion is assumed.

The original published Discussion p.936 was reviewed directly. The larger-species sampling request is addressed in its linear orbit-symmetry setting. Stochastic mixture membership and the original AICc ranking are separate from this calibrated selector. No complete published answer was verified in the bounded search, so the result remains Claimed.

All three exact suites were rerun. They check 24,039 base assertions, 5,460 independent SSM paths and 16,118 selector assertions, including sparse/dense median agreement and deterministic 64-taxon examples. These are correctness checks; they do not benchmark empirical phylogenetic performance. Metadata, PDF layout and standalone archive are checked separately.
