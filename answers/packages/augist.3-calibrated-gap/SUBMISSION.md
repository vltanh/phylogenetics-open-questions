# Palomar draft package

Extract `submission.zip` into an independent directory. The project in `lean/` pins the toolchain, mathlib, and transitive dependencies. Challenge and Solution use the same finite law and loss definitions. All twelve proofs are unfinished. Lean and Comparator were deferred.

| Declaration in `CalibratedGapChallenge` | Manuscript correspondence |
| --- | --- |
| `reference_shift` | Theorem 1, common reference shift |
| `histogram_convolution` | Theorem 1, convolution of relative score histograms |
| `bank_reuse_variance` | Proposition 2, variance with reused saved banks |
| `mismatch_gap` | Proposition 3, MDC mismatch gap on a rooted triple |
| `triple_mean_monotone` | Proposition 3, monotonicity of the exact mean gap |
| `orbit_tilt_tail` | Theorem 4, conditional stochastic dominance of the orbit reference |
| `exact_permutation_level` | Theorem 4, finite exact permutation level |
| `monte_carlo_permutation_level` | Theorem 4, finite Monte Carlo permutation level |
| `prescribed_kingman_path` | Theorem 6, prescribed genealogy mergers on a Kingman edge |
| `finite_channel_tail_polynomial` | Theorem 6, summing finite bank channels yields the tail polynomial |
| `grid_upper_bound` | Theorem 7, nearest grid nuisance bound |
| `composite_null_level` | Theorem 7, finite composite-null test level |

The draft states the conditioned orbit laws directly. A nondecreasing function of the latent topology's reported count on a finite orbit can be extended monotonically to all natural counts, as the Lean definition requires. The full species-edge genealogy enumeration, operation bounds and singleton power corollary are left in the paper.

[Lean toolchain](lean/lean-toolchain) · [Lake manifest](lean/lake-manifest.json) · [Comparator](lean/palomar/CalibratedGap/comparator.json) · [Palomar metadata](lean/palomar/CalibratedGap/formalization.yaml)
