# Paper–Lean theorem map

**Question status: Partial.** Every numbered assertion in the manuscript is covered below. The draft has 43 targets and has not been compiled.

Definitions are copied verbatim from `lean/GaussianBoundary/Defs.lean` into the independent Challenge. The generated theorem headers are identical across library, Challenge, and Solution. The Challenge namespace is `GaussianBoundaryChallenge`; the library namespace is `GaussianBoundary`.

## Exact targets

| Target | Paper assertion |
| --- | --- |
| `scalar_gap_nonneg` | Lemma 1: scalar barrier — scalar gap nonneg |
| `scalar_gap_zero_iff` | Lemma 1: scalar barrier — scalar gap zero iff |
| `sqrt_gap` | Lemma 1: scalar barrier — sqrt gap |
| `sqrt_deviation` | Lemma 1: scalar barrier — sqrt deviation |
| `eigenvalue_deviation` | Lemma 1: scalar barrier — eigenvalue deviation |
| `eigenvalue_interval` | Lemma 1: scalar barrier — eigenvalue interval |
| `scalar_sublevel_bounds` | Lemma 1: scalar barrier — scalar sublevel bounds |
| `spectral_bound_tendsto` | Lemma 1: scalar barrier — spectral bound tendsto |
| `stein_spectral` | Lemma 2: exact Gaussian algebra and approximate minima — stein spectral |
| `stein_nonneg` | Lemma 2: exact Gaussian algebra and approximate minima — stein nonneg |
| `eigenvalue_gap_le` | Lemma 2: exact Gaussian algebra and approximate minima — eigenvalue gap le |
| `sqrt_positive` | Lemma 2: exact Gaussian algebra and approximate minima — sqrt positive |
| `whitened_positive` | Lemma 2: exact Gaussian algebra and approximate minima — whitened positive |
| `whitened_trace` | Lemma 2: exact Gaussian algebra and approximate minima — whitened trace |
| `whitened_det` | Lemma 2: exact Gaussian algebra and approximate minima — whitened det |
| `quadratic_nonneg` | Lemma 2: exact Gaussian algebra and approximate minima — quadratic nonneg |
| `excess_decomposition` | Lemma 2: exact Gaussian algebra and approximate minima — excess decomposition |
| `gaussian_excess_nonneg` | Lemma 2: exact Gaussian algebra and approximate minima — gaussian excess nonneg |
| `approximate_minimum_exists` | Lemma 2: exact Gaussian algebra and approximate minima — approximate minimum exists |
| `likelihood_certificate` | Theorem 3: observable likelihood certificate — likelihood certificate |
| `likelihood_eigenvalue_certificate` | Theorem 3: observable likelihood certificate — likelihood eigenvalue certificate |
| `likelihood_eigenvalue_sublevel` | Theorem 3: observable likelihood certificate — likelihood eigenvalue sublevel |
| `spectral_entry_bound` | Theorem 3: observable likelihood certificate — spectral entry bound |
| `likelihood_entry_certificate` | Theorem 3: observable likelihood certificate — likelihood entry certificate |
| `covariance_reconstruction` | Theorem 3: observable likelihood certificate — covariance reconstruction |
| `mean_coordinate_bound` | Theorem 3: observable likelihood certificate — mean coordinate bound |
| `excess_at_truth_tendsto` | Theorem 4: deterministic and almost-sure moment consistency — excess at truth tendsto |
| `inverse_tendsto` | Theorem 4: deterministic and almost-sure moment consistency — inverse tendsto |
| `sqrt_tendsto` | Theorem 4: deterministic and almost-sure moment consistency — sqrt tendsto |
| `whitened_tendsto` | Theorem 4: deterministic and almost-sure moment consistency — whitened tendsto |
| `covariance_consistency` | Theorem 4: deterministic and almost-sure moment consistency — covariance consistency |
| `mean_consistency` | Theorem 4: deterministic and almost-sure moment consistency — mean consistency |
| `ae_moment_consistency` | Theorem 4: deterministic and almost-sure moment consistency — ae moment consistency |
| `clade_covariance_psd` | Theorem 5: concrete covariance-cone and tree-distance geometry — clade covariance psd |
| `clade_trace` | Theorem 5: concrete covariance-cone and tree-distance geometry — clade trace |
| `weight_le_trace` | Theorem 5: concrete covariance-cone and tree-distance geometry — weight le trace |
| `clade_covariance_continuous` | Theorem 5: concrete covariance-cone and tree-distance geometry — clade covariance continuous |
| `clade_distance_identity` | Theorem 5: concrete covariance-cone and tree-distance geometry — clade distance identity |
| `covariance_from_augmented_distance` | Theorem 5: concrete covariance-cone and tree-distance geometry — covariance from augmented distance |
| `augmented_distance_tendsto` | Theorem 5: concrete covariance-cone and tree-distance geometry — augmented distance tendsto |
| `clade_cone_closed` | Theorem 5: concrete covariance-cone and tree-distance geometry — clade cone closed |
| `finite_clade_family_closed` | Theorem 5: concrete covariance-cone and tree-distance geometry — finite clade family closed |
| `eventual_topology` | Theorem 5: concrete covariance-cone and tree-distance geometry — eventual topology |

## Scope and interfaces

- The scalar square-root bound uses Mathlib's `Real.sqrt`, which is zero on negative arguments. The manuscript extends `r(d)` by zero there, so its continuity statement has the same domain.
- `gaussianLoss` is the actual matrix log-determinant/trace/quadratic objective, not an abstract loss assumed to be coercive. The library proves its spectral decomposition and bounds.
- `covariance_consistency` and `mean_consistency` assume empirical moments converge and that each fit beats the truth up to vanishing tolerance. They do not assume bounded fits, compact feasible spaces, uniform likelihood convergence, or estimator consistency.
- All-index empirical positive definiteness is the formal deterministic interface. The iid Gaussian application applies it on each sample path after reindexing beyond its finite non-PD prefix. The iid moment strong law and openness of the SPD cone are explicit standard background.
- `ae_moment_consistency` is an exact almost-sure wrapper around the pathwise result. It assumes the moment-convergence events, not raw Gaussian sample construction.
- `approximate_minimum_exists` proves existence for every nonempty feasible Gaussian family and positive tolerance. Exact attainment is not asserted. Exact MLE consistency is conditional on existence and follows from tolerance zero.
- Clade features are arbitrary fixed real vectors. Positive semidefiniteness needs only nonnegative weights; coefficient bounds and closedness require a coordinate equal to one in each feature. Nonempty Brownian indicator clades satisfy this explicitly. Laminarity is not needed for those results.
- `augmentedDistance` uses `Option I`, with `none` the ancestral taxon. Its inverse covariance formula and continuity are proved. The interpretation as tree path lengths follows from clade indicators; classical graph reconstruction is cited background.
- `eventual_topology` assumes the true covariance lies outside each wrong closed cone. This is the exact identification interface; it is not automatic for zero-edge unresolved trees. No theorem silently identifies all original article parameters.

## External background used through Mathlib

The real logarithm inequality; Hermitian spectral decomposition; positivity and continuity of matrix square roots; matrix inverse continuity; positive-form Cauchy–Schwarz; finite-dimensional interval compactness and sequential closedness. These are imported theorems, not new axioms.

## Remaining catalogue work

Obtain and match the original article's complete model, `κ`, equivalence relation and metric; discharge its full tree-parameter identification/continuity; check exact attainment if required. The overall label remains Partial even though the explicit Gaussian results have complete mathematical proof drafts.
