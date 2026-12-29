# Paper-to-Lean correspondence

All 20 listed original targets compile and are accepted by Lean and NanoDa. The enforcing whole-library audit checks 440 declarations with standard axioms only; see VERIFICATION.md.

| Paper statement | Library declaration | Palomar target |
|---|---|---|
| Section 3, finite MSC event construction | `ExactStar.caterpillar_law_events` in `Model.lean` | `ExactStarChallenge.caterpillar_law_events` |
| Section 3, finite MSC event construction | `ExactStar.balanced_law_events` in `Model.lean` | `ExactStarChallenge.balanced_law_events` |
| Section 3, event-law nonnegativity | `ExactStar.laws_nonnegative` in `Model.lean` | `ExactStarChallenge.laws_nonnegative` |
| Section 3, probability normalization | `ExactStar.laws_normalized` in `Model.lean` | `ExactStarChallenge.laws_normalized` |
| Sections 2-4, arbitrary taxon relabelling | `ExactStar.accuracy_relabel` in `Model.lean` | `ExactStarChallenge.accuracy_relabel` |
| Theorem 4, exact law for the three-locus witness | `ExactStar.half_balanced_cast` in `Model.lean` | `ExactStarChallenge.half_balanced_cast` |
| Theorem 2, profilewise numbering cells | `ExactStar.profile_cell_equality` in `Finite.lean` | `ExactStarChallenge.profile_cell_equality` |
| Theorem 2, exact caterpillar success polynomials | `ExactStar.accuracyC_eq` in `Finite.lean` | `ExactStarChallenge.accuracyC_eq` |
| Theorem 2, exact balanced success polynomials | `ExactStar.accuracyB_eq` in `Finite.lean` | `ExactStarChallenge.accuracyB_eq` |
| Theorem 1(1), arbitrary-profile balanced equality | `ExactStar.balanced_profile_equality` in `Main.lean` | `ExactStarChallenge.balanced_profile_equality` |
| Equation (2), eight-term iid caterpillar certificate | `ExactStar.arbitrary_law_gain` in `Main.lean` | `ExactStarChallenge.arbitrary_law_gain` |
| Theorem 1, exact MSC gain | `ExactStar.mixture_caterpillar_gap` in `Main.lean` | `ExactStarChallenge.mixture_caterpillar_gap` |
| Theorem 1 proof, complete balanced mixture gap | `ExactStar.mixture_balanced_gap` in `Main.lean` | `ExactStarChallenge.mixture_balanced_gap` |
| Theorem 1, uniform two-locus improvement | `ExactStar.universal_improvement` in `Main.lean` | `ExactStarChallenge.universal_improvement` |
| Theorem 1, quantitative gain lower bound | `ExactStar.catGain_lower_bound` in `RiskAlgebra.lean` | `ExactStarChallenge.catGain_lower_bound` |
| Theorem 1(2), unique universal mixing weight | `ExactStar.unique_mixture_weight` in `Main.lean` | `ExactStarChallenge.unique_mixture_weight` |
| Theorem 1(3), no alternative fixed numbering dominates | `ExactStar.no_fixed_improvement` in `Main.lean` | `ExactStarChallenge.no_fixed_improvement` |
| Theorem 3, all caterpillar maximizers | `ExactStar.optimal_caterpillar_iff` in `Main.lean` | `ExactStarChallenge.optimal_caterpillar_iff` |
| Theorem 3, all balanced maximizers | `ExactStar.optimal_balanced_iff` in `Main.lean` | `ExactStarChallenge.optimal_balanced_iff` |
| Theorem 4, exact failure at three loci | `ExactStar.three_locus_boundary` in `Main.lean` | `ExactStarChallenge.three_locus_boundary` |

The independent Challenge copies the canonical definitions byte for byte and imports only Mathlib. The Solution imports the proof library and repeats every statement exactly. Deliberate Challenge placeholders are the only admitted statements.

The parameter conversion X=exp(-b1), Y=exp(-b2) uses the standard MSC branch-event probabilities. The finite event distribution and ancestral pair-merger calculation are formalized; the underlying continuous-time probability space is not. The Python implementation is not extracted verified code.
