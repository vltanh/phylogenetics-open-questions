# Paper-to-Lean theorem correspondence (22 literal target interfaces)

All 22 Solution targets passed the pinned Lean build and standard axiom audit. It formalizes ordinary finite-dimensional inequalities, sign logic and the algebraic pieces of the confidence result. The paper establishes the corresponding BHV geometry and statistics using classical published inputs; there is no pretence that a metric tree-space probability measure is already completely implemented in Lean.

| Paper result | Formal targets | Exact scope |
|---|---|---|
| Lemma 1, risk formula and exact minimizing radius | `page_risk_expansion`, `page_nonpositive_min`, `page_square_gap`, `positive_ray_length` | Scalar quadratic risk and unique optimum on a single positive ray; external BHV metric factorization gives the risk formula. |
| Lemma 1, only one active page | `no_two_positive_from_masses`, `unique_positive_page` | Contradiction from the necessary mass inequalities, independent of page dimension. |
| Theorem 3, population page selection and origin | `positive_page_certificate`, `negative_page_certificate`, `certify_origin`, `rounded_margin_positive`, `rounded_margin_negative` | Exact strict sign transfer for given deterministic error bounds, including zero margins. |
| Lemma 2, stability under same/switching pages | `rayRadius_lipschitz`, `same_page_radial_bound`, `switched_winners_bound`, `switched_page_distance_bound`, `missed_positive_bound` | Literal scalar margin constraints, page switching, and radial wedge distances. Full nonexpansivity of the **vector** soft-threshold map is proved on paper via monotonicity of convex subgradients, not implemented as a complete Lean proximal library. |
| Theorem 3, product confidence geometry | `product_confidence_radius`, `radius_sq_nonnegative` | Squares and sums of provided component distance bounds; abstract product metric identification is geometric paper-level input. |
| Theorem 3, dyadic union and reported confidence | `dyadic_probability_certificate`, `coverage_from_good_event` | Rational probability arithmetic given failure-event bounds. The **probabilistic construction**, vector-valued McDiarmid and scalar Hoeffding inputs, and the positive-orthant bounded-difference estimate are proved/explained on paper and credited, but not embedded as a Lean random-tree distribution. |
| Theorem 4, impossibility | `unbounded_contamination`, `zero_sample_probability` | Exact existence of a defeating outlier and finite-product probability. The observational indistinguishability argument is on paper. |

## Geometry/probability identification boundary

The manuscript proves that deleting splits outside an a priori family is 1-Lipschitz, that complete-multipartite incompatibility gives a metric product of Euclidean orthant wedges, and that the barycenter objective separates as its page-risk expansion. These are **paper-level lemmas**, and Lean does not construct the concrete tree-space quotient or globally verify the metric factorization.

The manuscript applies published CAT(0), proximal-map, McDiarmid, and Hoeffding facts. The Lean targets neither declare them as new axioms nor claim to formalize them end-to-end; instead, they prove the deterministic inequalities and final conditional logic needed after those results. `dyadic_probability_certificate` assumes the explicit bad-event probability bound as a theorem hypothesis; `coverage_from_good_event` assumes the corresponding good-event inclusion. This is a material formal boundary, not a hidden unconditional theorem.

## Independent Palomar replay

Run `python lean/scripts/sync_submission.py` after editing canonical Lean. Challenge imports only Mathlib plus copied definitions and contains exactly 22 deliberate target placeholders; Solution imports only Mathlib, with a complete textual replay of canonical modules in the distinct namespace `BHVConfidenceChallenge`, not importing their proofs. All target signatures are literal copies (except namespace). `comparator.json` selects all 22 and permits only `propext`, `Quot.sound`, and `Classical.choice`; `Audit.lean` lists prepared axiom inspection commands.

Use `sync_submission.py --check` and `checks/package_check.py` for source and archive checks. From the Lean root, run `lake build` and `lake env lean scripts/Audit.lean` to reproduce the build and axiom printout. Comparator and NanoDa remain pending.
