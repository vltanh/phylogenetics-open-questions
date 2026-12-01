# Source and repository audit (2026-11-30)

**Question:** `billera2001.2` — Billera, Holmes and Vogtmann (2001), Motivation p. 737; compare strict, majority, Bayesian, and geometric consensus. **Overall status: Partial**. The original problem is broad and includes methods not treated here.

## Repository audit

- An all-state GitHub PR search for the exact catalogue ID `billera2001.2` found **no earlier question-specific PR** at selection time.
- **Existing PR #44** — `owen2011-fast.1-orthant-socp-centroids` formulates a candidate-orthant SOCP, and `lin2017.1-open-book-hulls` computes geodesic convex hulls inside a *single* open book. It does not supply the present exact **global Fréchet mean** over arbitrary numbers of components of positive-dimensional orthants; neither earlier result is claimed as new. [PR #44](https://github.com/vltanh/phylogenetics-open-questions/pull/44).
- Other existing work on BHV medians, PCA, and tropical means is excluded. A negative search is not a guarantee of exhaustive novelty across all branches and literature.

## Literature and priority

1. **Billera–Holmes–Vogtmann (2001)** [doi:10.1006/aama.2001.0759](https://doi.org/10.1006/aama.2001.0759): source question and CAT(0) BHV orthant geometry.
2. **Owen–Provan (2011)** [doi:10.1109/TCBB.2010.3](https://doi.org/10.1109/TCBB.2010.3): polynomial BHV geodesics, geometric support, and path-space formalism.
3. **Miller–Owen–Provan (2015)** [doi:10.1016/j.aam.2015.04.002](https://doi.org/10.1016/j.aam.2015.04.002): BHV mean calculations and polyhedral optimization; numerical and geometric foundations, no unrestricted closed formula.
4. **Brown–Owen (2020)** [doi:10.1093/sysbio/syz041](https://doi.org/10.1093/sysbio/syz041): means and variance in phylogenetic tree space.
5. **Anaya et al. (2020)** [doi:10.1016/j.aam.2020.102072](https://doi.org/10.1016/j.aam.2020.102072): **already proves a general sufficient condition on summed lengths of incompatible splits** and directional criteria for BHV mean support. It is not claimed as new. Our contribution is the fully explicit necessary-and-sufficient criterion, exact mean vectors, finite graph recognition, and stability under the **complete-multipartite component** condition; these are a specialization/corollary of broader geometry, not a new proof of CAT(0).
6. **BHV review (2017)** [PMC5837343](https://pmc.ncbi.nlm.nih.gov/articles/PMC5837343/): existing distinctions among strict/majority consensus and geodesic squared-loss averaging.

Targeted searches used `BHV Fréchet mean incompatibility graph complete multipartite`, `BHV multi-open-book orthants mean closed form`, `Fréchet mean treespace sum of incompatible edge lengths`, `metric wedge orthants mean`, and author-title combinations. No source located explicitly states the complete multipartite class, page-norm formula, recognition obstruction, and perturbation theorem as one result. This does **not** establish publication priority; it may be viewed as a structured exact corollary of known theory. Human specialist and comprehensive search remain needed.

## Scope and algorithmic boundaries

- **Proposed new:** global exact page-norm optimizer for complete-multipartite observed conflicts; a polynomial graph recognition test with incompatibility/compatibility triple; sharp stability; exact implementation; strict `K_{2,2}` example; clique rational fast path; frequency reversal.
- **Known background:** CAT(0) and geodesic uniqueness; nonexpansive pruning; Euclidean wedge and open-book mean optimization; general split-weight sufficiency and BHV mean algorithms.
- **Computational limitation:** with rational inputs in positive-dimensional pages, comparisons of sums of square roots are exact algebraic decisions, but a polynomial Turing-bit complexity bound is not claimed. The `consensus.py` clique-only solver **does** have polynomial rational bit complexity. The symbolic solver fails explicitly rather than returning an unverified floating-point sign.
- **Remaining original questions:** general exact BHV mean; Bayesian/credible-set comparison; non-multipartite conflicts; statistical calibration and uncertainty of sample margins.
