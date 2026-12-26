# Source and verification audit

## Question and source model

The selected row is `misa.7` in the catalogue snapshot recorded in [SELECTION.md](SELECTION.md). It asks whether constituent distances are unique from the mixture’s distances to reference taxa, under the authors’ model, and observes failure for one or two references.

Primary source inspected: Balaban–Mirarab, *Phylogenetic double placement of mixed samples* (2020), [DOI](https://doi.org/10.1093/bioinformatics/btaa489), [full primary article](https://pmc.ncbi.nlm.nih.gov/articles/PMC7355250/). Relevant locations are approximating equation (4), the preceding JC correction, and Section 5.2, “Shortcomings and future work.”

The draft uses the **nonlinear approximating equation (4)**. It does not claim a result for the earlier triple-intersection formula or replace the observation with the arithmetic mean of constituent distances. With hidden-cherry coordinates, the relevant distances are r+t+α, r+t+β, and α+β. Their sum is 2(r+t+α+β), so the source restriction becomes r+t+α+β < 1. The exponential substitution and the factor 4^k cancel exactly to give the response used in the manuscript and Lean definitions. The package independently tests the original path-length formula against the rational response.

The source’s implementation omits cherries, but this is a search limitation rather than an exclusion from its mathematical mixture equation. The positive theorem addresses that omitted configuration at a known attachment point. It therefore strengthens the source’s intended direction without claiming to solve general placement identifiability.

## Literature boundary

The targeted search included the source title, its identifiability question, hidden-cherry terminology, later mixture/deconvolution work, and the repository history/PR inventory in SELECTION.md. No existing project directory or PR for misa.7 was found in the checked snapshot.

Later primary work inspected: Arasti, Şapcı, Rachtman, El-Kebir, and Mirarab, *Deconvolving phylogenetic distance mixtures*, 2026, [DOI](https://doi.org/10.64898/2026.01.18.700179), [primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC12871782/). Its PDD model is a weighted arithmetic mixture of distances. Its terminal-length nonidentifiability is acknowledged but is not the observation equation in this package.

The elementary Chebyshev/Rolle property and polynomial interpolation are classical. They are not claimed as new theorems in isolation. The proposed source-specific contribution is the nonlinear coefficient inverse, its six-radius sufficient condition for the unrestricted cherry parameter class at a known attachment, and the fixed-mutual-distance all-k obstruction under the source divergence constraint. The search is bounded and does not certify priority or absence of concurrent work.

## Statement correspondence

| Paper | Lean content | Scope |
| --- | --- | --- |
| Proposition 1 | `cherry_model`, `profile_eval`, `profile_degree`, `profile_coefficient`, `response_pos`, `observation_eq_iff` | Exact equation substitution; polynomial structure; positive response; true observation equivalence. |
| Theorem 2 | `moment_identity`, `moments_identify`, `profile_identifies`, `product_inverse`, `stem_inverse`, `pendant_inverse` | Coefficient identification and explicit inverse, up to constituent exchange. |
| Lemma 3 | `Chebyshev.sampled_zero` | Arbitrary natural exponent, nonnegative slopes, repeated slopes and zero weights allowed. |
| Theorem 4 | `finite_reference_identifies`, `observed_reference_identifies`, `six_reference_identifies`, `sampling_identifies` | min(k+1,6) distinct positive radial attenuations; attachment coordinate known. |
| Proposition 5 | `response_one`, `positive_one_collision` | Explicit all-radius ambiguity at k=1. |
| Theorem 6 | `equal_radius_collision`, `arbitrarily_many_references`, `source_region`, `baseline_source_region`, `unequal_constituent_distances` | All-k equal-radius obstruction and strict source bound; nonempty reference sets give distinct distance vectors. |

The standalone targets copy the complete definition block, including the nested `MisaCherry.Chebyshev.profile` definition. They do not assume identifiability, tree reconstruction, a sampling lemma, or a custom analytic axiom. The Challenge imports only Mathlib. Solution targets have exactly the same statement types, generated from the source declarations with outer binders written as explicit universal quantification.

The formal model is the stated length-coordinate hidden-cherry model. A star realizes equal reference radii; no graph data structure or parser is formalized. The increasing finite sample sequence in the sampling target is obtained by sorting distinct positive attenuations. The map exp(−4r/3) is injective and reverses order. These elementary representation steps are explicit mathematical interpretation, not a claim of a verified graph implementation.

## Review and checks actually performed

1. Primary-source equation and domain audit, including later linear-mixture literature.
2. Independent algebraic review of product recovery, the quadratic stem identity, and uniqueness up to label exchange.
3. Independent review of the Rolle induction and its six-term application.
4. Inspection of the pinned Mathlib source for major APIs: polynomial coefficient/evaluation and interpolation lemmas, power monotonicity/injectivity, logarithmic and root identities, the intermediate value theorem, Rolle’s theorem, and constancy from zero derivative.
5. **414 Python checks**, with category counts saved in [results.json](../checks/results.json). Exact rational comparisons establish the sampled collision brackets; the all-k theorem is proved symbolically in the paper/source, not inferred from finitely many tests.
6. Textual verification of 24 generated Challenge/Solution targets, their complete definition block, the comparator allowlist, all audit imports, and pinned dependency revision. No proof placeholders occur outside the independent Challenge.
7. Validation of `formalization.yaml` against the official **v0.4** JSON schema and exact coverage of the comparator target list.
8. Two-pass PDF compilation and inspection of every rendered page. No unresolved references or overflowing mathematical displays remained.

These are source and mathematical checks. **Lean elaboration, kernel checking, the enforcing axiom audit, Palomar Comparator, and NanoDa were not executed.** The absence of source-level proof holes does not establish that Lean accepts the draft. The metadata states this explicitly. No Palomar upload or submission is claimed.

## Remaining work

The source draft should next be elaborated against the pinned toolchain, and any tactic/API issues repaired before calling it kernel-verified. Run the enforcing axiom audit and the independent Comparator/NanoDa checks after a successful build.

Mathematically, the sharp number of distinct radii, a stable solver using six noisy observations, unknown attachment points, and noncherry configurations remain open. The k+1-reference prototype provides a concrete recovery procedure, but its O(k²) count concerns field operations for interpolation and excludes bit complexity and root evaluation. No generic full-placement uniqueness claim is made.
