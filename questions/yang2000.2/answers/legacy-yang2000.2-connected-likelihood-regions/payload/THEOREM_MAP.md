# Paper / Lean correspondence

All names are in namespace `MLRegions`. The generator copies the actual library into `MLRegionsChallenge` for both standalone submission files; only the Challenge's selected theorem bodies become placeholders.

| Paper | Lean target | Exact scope |
|---|---|---|
| Lemma 2.1 | `self_score_max`, `self_score_strict` | Actual finite real log sums, normalized nonnegative vectors, explicit support inclusion; strictness iff distributions differ |
| Theorem 2.2 | `optimal_mix`, `optimal_mix_strict` | Actual global likelihood optimization over any valid model; endpoints included, positive interpolation gives strict distribution optimum |
| Proposition 2.3 | `approximate_gap` | Exact score identity and an assumed initial error bound against the stated competitor |
| Theorem 3.1 | `region_path_connected`, `parameterized_region_path_connected` | Mathlib `IsPathConnected`; no optimizer selection continuity or uniqueness hypothesis |
| Theorem 3.2 | `separated_region_path_connected` | Actual strict finite-score comparisons; disjoint fitted core and competing set are explicit |
| Theorem 3.3 | `selected_region_path_connected` | An arbitrary selector that really returns a finite global optimizer for every probability vector |
| Proposition 3.4 | `slide_continuous`, `slide_preserves_incidence`, `slide_endpoints`, `slide_fixes_diagonal` | The four properties constituting the explicit strong deformation retraction; no abstract homotopy-equivalence datatype |
| Theorem 4.1 | `emitted_probability`, `emitted_continuous`, `productDomain_path_connected`, `finite_generator_region`, `restricted_generator_region` | Literal independent finite random choices, deterministic observation map, finite sum/product law; no assumed normalization of that constructed law |
| End of §4 | `saturated_region` | Region identity for the full simplex, showing that arbitrary disconnected cores cannot be covered |

## Boundaries

The finite-generator observation map is arbitrary. The paper explains how a fixed finite tree supplies that map through root-to-leaf evaluation; Lean does not formalize a separate graph-tree datatype or the traversal equivalence. This interpretation does not contain the likelihood-region conclusion, and the formal generator theorem is stronger in allowing every deterministic observation map.

The upper-semicontinuity argument for existence of maximizers in compact models, identifiability of particular substitution models, and the path-connectedness of particular continuous-time parameter restrictions are mathematical applications outside the formal core. Their hypotheses are stated explicitly where used. `Optimal` requires a finite attained optimizer; there is no hidden existence axiom.

Generic log-cell convexity is credited to published work. The new draft proves its own likelihood and connectivity statements from the scalar logarithm inequality and standard topology; it does not import that published theorem as an axiom.

## Source review, not compilation

The reference layout is followed, with 19 target statements and source checks. Compilation and comparator execution were deliberately not performed. No theorem is described as kernel checked or Palomar accepted.
