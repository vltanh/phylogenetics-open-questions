# Scope and paper–proof correspondence

## Exact question

`allman2017.1`, from Allman, Kubatko and Rhodes (2017), asks for the distribution of true split scores under a fixed substitution model with specified tree parameters, and when the tree is unknown. This directory belongs only to that question. The probabilistic consequences for normalized true-versus-false scores are ancillary; this is not a second question package.

## Established

1. **An exact combinatorial certificate.** The maximum pair agreement is less than `b` exactly when every size-`b` restriction is injective on the observed support. This implies simultaneous injectivity on both sides of every eligible split.
2. **Actual weighted empirical spectra.** The observed count matrix becomes diagonal under explicit row and column bijections. Its Gram characteristic roots are the squared weights. The original score, arbitrary positive weighting, zero-weight edge cases, and bootstrap persistence follow.
3. **An actual JC sampling bound.** Literal four-state transition rows, coincidence probabilities, normalized conditional parent/tip laws, marginalization, product moments and the site-pair union bound yield a large common score atom. An arbitrary dependent ancestral-state distribution is allowed. The concrete `θ=1/3` family gives the factor `(8/9)^m`.
4. **An information bound.** A common event of mass at least `1−δ` limits `M`-hypothesis success to `δ+(1−δ)/M`. The supplied finite proof handles randomized success functions and model-dependent extra mass on the common output. Bootstrap count randomization has a common conditional law, as explained in the paper and supported by the universal reweighting theorem.
5. **An explicit contrasting family.** All branches are positive and finite; binary paths have an explicit bound on their number of internal edges. Literal JC kernel composition gives a uniform probability gap. The Lean recovery theorem applies the existing bounded-variable Hoeffding proof, derives the two tails and anchor union bound, and proves the logarithmic budget. It does not assume a tail conclusion.

## Formal definitions and boundaries

The deterministic weighted certificate is applied to the distinct observed support. The probabilistic event `G_b^(N)` is instead applied to **all `N` raw sampled column indices, before merging duplicates**. For the stated range `1≤b≤floor(n/2)`, that event excludes duplicate columns and implies `D=N` with unit weights. The common unweighted score and model-independent bootstrap count law use this raw-column event. Lean already uses `Separated X b` on those original sample indices in its probability theorems; the two applications are now distinguished explicitly in the paper notation.

The score is defined from the sorted roots of the real Gram characteristic polynomial. `squared_spectrum_eigenvalues` connects that definition to Mathlib’s sorted Hermitian eigenvalues. The flattened matrix is indexed by observed row and column restrictions, exactly as in the paper. Padding by unobserved restrictions only adds zero singular values; that elementary block-matrix fact is explained in the paper rather than represented as an additional padding datatype.

`HasAncestralPairLaw` is an equality between the actual observed pair marginal and a normalized mixture of independent pendant transitions, with the parents themselves allowed arbitrary dependence. `ancestral_joint_marginal` proves the equality for the explicit parent/tip joint law. The paper derives this representation from the standard tree product density by summing internal states; this generative interpretation is not replaced by an independence assumption on unconditional leaves.

The general tree graph construction and the standard `n−3` internal-edge count are given in the manuscript. Lean proves the resulting JC path transition and every path-length/fidelity calculation used in the construction. It does not define arbitrary tree graph isomorphisms or a sequence simulator. For recovery, independent sites give independent pair-match indicators; the measure-theoretic theorem assumes those literal bounded indicators, their measurability, their independence within each taxon comparison, and their means. It does not assume independence between comparisons.

All new computational, spectral, finite-probability, decision and recovery calculations have complete source-level proof bodies, with 36 independent target statements. Standard background is credited. No compilation or kernel acceptance is asserted.

## Remaining open and excluded claims

- Full true-score distributions at arbitrary fixed parameters, distributions off the common atom, and behavior under additional substitution models.
- A matching sufficient sample bound for inference from balanced score vectors.
- Recovery of the whole binary topology in the contrasting family.
- Any lower bound for procedures allowed unbalanced scores, subflattenings or other alignment summaries.
- Any claim that every non-collapsed alignment gives separated true/false scores.
- Any claim of necessity of the certificate for all accidental scalar-score ties.
- A uniform positive lower bound on all within-side internal edge lengths as the taxon count grows.
- Benchmark evidence about a deployed software implementation, external Palomar submission, or kernel verification.

The diagnostic is sufficient for score equality and exact for the specified restriction-injectivity mechanism. The exponential lower bound is a necessary condition in the specified observation class, not an optimal threshold theorem.
