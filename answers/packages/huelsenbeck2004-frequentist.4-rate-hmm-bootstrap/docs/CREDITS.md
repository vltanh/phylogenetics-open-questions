# Credits and draft proof status

John P. Huelsenbeck and Bruce Rannala posed the question in *Systematic Biology* 53(6), p. 905. Joseph Felsenstein and Gary Churchill described the finite-state phylogenetic rate model. Hans R. Künsch developed the general stationary block bootstrap, and Susan Holmes discussed the use of block resampling for phylogenetic columns. The paper gives exact section and article references.

The-Anh Vu-Le directed this draft. OpenAI Codex assisted with the derivations, the exact arithmetic check, and the Lean statements. The draft has eight unfinished proofs in `lean/RateBootstrap/Proof.lean`.

| Declaration | Remaining formal proof |
| --- | --- |
| `lag_covariance` | Sum over hidden paths and factor distinct conditional emissions. |
| `variance_system` | Establish geometric convergence and solve on centered vectors and constants. |
| `sampling_limit` | Sum finite lag covariances and apply the bounded martingale limit theorem. |
| `conditional_variance` | Expand the product distribution of draws from the overlapping windows. |
| `variance_mean_square_bound` | Bound block fourth moments and covariance by geometric mixing. |
| `block_limit` | Use the triangular-array argument for conditional distributions. |
| `column_variance_limit` | Use the law of large numbers for the first two column moments. |
| `interval_coverage` | Derive Gaussian quantile convergence and unconditional coverage. |

The proof of simultaneous score-set coverage in the manuscript follows from the scalar theorem and the finite union bound. The Lean draft states the scalar theorem. Lean compilation and Comparator were deferred.
