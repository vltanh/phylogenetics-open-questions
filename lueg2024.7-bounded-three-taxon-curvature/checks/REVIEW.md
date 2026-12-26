# Research and review record

## Selection

The input was `questions.tsv` at main commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`. Filtering `hub=geometry`, `kind=theoretical`, and status other than solved gives 340 records. Existing PRs 6, 18, 33 and 44 already cover several attractive older targets: Tuffley lower bounds, common-partition upper bounds, LST neighborhood extrema, compatible orderings, signed star means, BHV geodesic certificates and conic means, tropical unique medians, symmetric consensus, ordinary median-polytope vertices, Stiefel containment, and open-book hulls. These were not repackaged as new results.

The parallel batch therefore selected the 2017 geometric-projection question, the 2020 BME lower-facet conjecture, the 2020 tropical PCA/median conjecture, and this precise 2024 Wald curvature assertion. The first three have older algorithmic or structural targets. The Wald problem was retained because the source's specific supporting example admits a short exact test and the result corrects an inference used to motivate further geometric work.

## Primary sources checked

- Lueg, Garba, Nye and Huckemann, *Foundations of the Wald Space for Phylogenetic Trees*, DOI 10.1112/jlms.12893: metric, Section 5.2, Example 5.2.1(1), Conjecture 5.2.2(i).
- Garba, Nye, Lueg and Huckemann, *Information geometry for phylogenetic trees*, DOI 10.1007/s00285-021-01553-x: Gaussian information metric and covariance embedding.
- Focused searches for Wald curvature corrections and the induced geometry of correlation matrices. The quotient-affine metric on correlations is a different metric and was not substituted for the source's induced metric. No earlier correction was located; exhaustive priority is not claimed.

## Independent mathematical review

A second agent derived the curvature at identity independently: ambient contribution `−1/8` and second-fundamental-form contribution `+1/4`, for unit off-diagonal tangent matrices, giving `+1/8`. It verified the normal projection using `H=P∘P`, the bivector polarization signs, and the elementary representation of every bivector. It independently computed exact extrema at `r=0,1/5,1/2,3/4`, obtaining respectively `(1/8,1/8)`, `(−65/729,920/6561)`, `(−113/324,11/324)`, and `(−157/343,−2/833)`, matching the paper.

The coordinating agent derived a separate Christoffel-symbol implementation from first and second metric derivatives. Twelve exact rational comparisons with the Gauss implementation passed. Symbolic checks establish the rational spectrum identities, the positive-factor formula for the spectral gap, the full arbitrary-plane identity at `I`, the limits, and the separated two-edge metric.

## Formal boundaries

The formal definitions give the actual unit-diagonal covariance matrix, its explicit rational inverse, the trace metric, normal-projection bilinear forms and the Gauss numerator. Theorems prove the new algebraic and analytic claims from these expressions. Standard differential geometry identifies this expression with the induced sectional curvature. That identification is derived in the manuscript using the standard Gauss equation; a general smooth-manifold curvature library is not part of this draft.

Source-level review found and corrected missing noncomputability declarations and made determinant nonvanishing hypotheses explicit for rational identities. A second agent source-reviewed the final uniform quantifiers, denominator estimates, explicit formulas, proof boundaries and package metadata and found no concrete discrepancy. The copied Challenge definitions and all 16 target statements are checked against the library. The metadata validates against the v0.4 schema. All five PDF pages were rendered and visually reviewed; the final TeX build has no undefined references or overfull boxes. No local Lean compiler or comparator was run. Passing these checks must not be described as kernel verification.

## Remaining work

Compile the pinned project, resolve any elaboration/tactic issues, execute the axiom audit and comparator, and obtain independent human/novelty review before submission. Mathematically, the maximal-grove behavior for four or more taxa, exact cut loci, and the separate Alexandrov-curvature conjecture remain open here. The all-plane result for three taxa does not automatically transfer to singular higher-dimensional covariance images.
