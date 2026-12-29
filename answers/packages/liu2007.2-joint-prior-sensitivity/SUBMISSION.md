# Palomar source package

Extract `submission.zip` and use the pinned Lean project at `lean/`. Its Challenge and Solution use the same imported definitions and theorem statements. The sources are a draft, with compilation and Comparator deferred. The archive is self-contained except for the pinned Lean and Mathlib dependencies.

| Draft declaration in `JointPriorChallenge` | Paper scope |
| --- | --- |
| `reweight_posteriors` | Theorem 1 joint and species reweighting, finitely many candidates and gene outcomes |
| `finite_prior_change` | Theorem 1 finite invariance, total variation and equality criterion |
| `inverse_evidence` | Section 2 realization of arbitrary posterior weights at positive evidence |
| `matching_contrast` | Theorem 2 product contrast and reconstruction |
| `matching_tv_bound` | Theorem 2 coordinate bound |
| `sharp_locus_count` | Theorem 3 finite trio tables and distinct positive posterior weight witnesses |
| `decoder_bound` | Theorem 4 total variation comparison using the affinity bound |
| `two_locus_map_reversal` | Example 1, with finite coalescent probabilities and exact posterior comparisons |

The main statements use finite probability mass functions. Distinct locus alphabets in the paper can be embedded into a common finite alphabet by zero padding. Theorem 1's measure-theoretic extension and the conversion between coalescent time and trio probabilities from Theorem 3 are documented in the paper. The prior-realization theorem applies to both weight vectors of the sharpness result. All eight Solution proofs currently contain `sorry`. Definitions contain no placeholders. No independent proof verification is claimed.

[Lean toolchain](lean/lean-toolchain), [Lake manifest](lean/lake-manifest.json), [Comparator configuration](lean/palomar/JointPrior/comparator.json), [Palomar metadata](lean/palomar/JointPrior/formalization.yaml).
