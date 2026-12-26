# Palomar draft package

Extract `submission.zip` into an independent directory. The project in `lean/` pins the toolchain, mathlib, and transitive dependencies. Challenge and Solution share the same statement interfaces. All seven proofs are unfinished. Lean and Comparator were deferred.

| Declaration in `ContinuousPottsChallenge` | Manuscript correspondence |
| --- | --- |
| `potts_product` | Section 3, multiplying fidelities along a path or across a call |
| `call_transfer_tv` | Lemma 2, transferring the Bayes success guarantee across two joint laws |
| `complete_law_tv_scale` | Lemma 2, total variation bound from the sum of squared scale errors |
| `centered_agreement_ratio` | Lemma 3, canceling common call fidelity in the cousin-to-sibling ratio |
| `agreement_rank_separation` | Section 3, uniform agreement gap across true kinship ranks |
| `band_error_edge_sum` | Theorem 1 proof, bandwise accumulation of scale errors |
| `complete_band_reconstruction` | Theorem 1, topology and scale inference with independent batches |

The output topology is represented by the graph distance matrix on labelled leaves, which determines the unrooted shape after suppressing a degree-two root. The main statement includes the simultaneous recovered-scale guarantee. Detailed algorithmic, identifiability, concentration and threshold arguments remain in the manuscript and checks.

[Lean toolchain](lean/lean-toolchain) · [Lake manifest](lean/lake-manifest.json) · [Comparator](lean/palomar/ContinuousPotts/comparator.json) · [Palomar metadata](lean/palomar/ContinuousPotts/formalization.yaml)
