# Paper–Lean correspondence

All named source declarations below are in `InfinitePrefix`. The standalone targets are in `InfinitePrefixChallenge`. The proof scripts are source-reviewed and uncompiled.

| Paper claim | Source declarations | What is represented |
|---|---|---|
| Actual single-site and whole-word channel | `site`, `step`, `site_lengths`, `step_lengths`, `step_mean`, `step_append_expect` | Independent flip/insertion/fair-bit draws; literal ordered lists |
| Independent genealogical families | `independent_channel_interchange`, `family`, `rootLaw`, `rootLaw_add_expect` | Exact concatenation of family words and commutation of independent draws |
| Infinite-prefix observation | `family_good`, `rootLaw_good`, `prefix_projective_consistency` | Every family stays nonempty; first `k` root sites exactly determine every leaf `k`-prefix |
| Lemma 2, inverse-power contraction | `inverse_nat_pow_chord`, `scaled_chord`, `step_inverse_moment`, `clade_inverse_moment` | Derived from actual word lengths, their support and their exact mean |
| Lemma 3, all-leaf coverage | `quadPotential_ge`, `bad_pointwise`, `four_bad_bound` | Finite sum over all leaves; no interleaf independence hypothesis |
| Lemma 4, common component | `singleton_domination`, `Law.select_two`, `Law.select_four`, `family_domination`, `prefix_absorbs_tail`, `observed_domination`, `common_mass_lower` | Six quiet top edges selected from the actual word law, with mass `q^6` |
| Theorem 1, arbitrary randomized testing | `prefix_testing_bound` | Any real-valued decision probability in `[0,1]` |
| Theorem 1, necessary budget | `necessary_prefix_budget` | Error at most `c/4` forces `1 ≤ 8 k^r (2a)^h` |
| Corollary 5, explicit example | `illustrative_contraction`, `illustrative_overlap`, `illustrative_ks` | Exact rational constants and the source threshold surrogate |
| Corollary 6, nearly linear exponents | `near_parameter_bounds`, `near_contraction`, `near_below_ks`, `near_overlap_formula`, `near_linear_prefix_bound`, `near_linear_exponent_choice` | Actual finite lower bound for fixed parameters, plus existence of integer `r(1−γ)>2` |

## Definitions and conventions

`Law α` is a literal finite tree of coin draws. `Valid` checks every coin parameter. `expect` is its recursively evaluated expectation. `bind` makes fresh independent draws. This is not an abstract assumption that unspecified observations satisfy the required bounds.

`clade p s h w` applies the word channel on a labelled complete binary tree of depth `h`. `family` explicitly implements six upper edges and either the `01|23` or the `02|13` clade arrangement. `rootLaw` concatenates independent root-site families, which is the original independent site channel regrouped by genealogy. The one-step append identity and interchange theorem justify this regrouping without conditioning on unknown alignment data.

`observe h k` retains all ordered first `k` bits at every leaf. `prefix_projective_consistency` proves equality of every observable expectation when any number of later root sites is appended. Thus the formal statements concern the exact finite cylinders of the infinite-root model.

The paper's logarithmic edge metric and asymptotic order expressions are interpretations of exact finite inequalities: `(1+p)/(1−2s)^2<2`, `1≤8k^r(2a)^h`, and `r(1−γ)>2`. No central limit theorem, unproved concentration estimate, assumed observational coupling, or assumed tree-identifiability statement is imported.

## Explicit boundary

The two tree shapes are represented by their labelled generative programs rather than a separate graph library. The elementary correspondence between their two clade assignments and two distinct unrooted quartet splits is described in the paper. The project does not formalize a general graph-to-program compiler or a general Kolmogorov-extension theorem; finite-cylinder consistency is proved directly and is sufficient for every finite-prefix experiment in the result.

Lean elaboration, kernel verification, executable axiom audits, Comparator and NanoDa have not been run. A complete proof script is not a claim of kernel verification. The independent Challenge contains the intended target placeholders; the library and Solution contain no `sorry`, `admit`, custom axioms or `native_decide`.
