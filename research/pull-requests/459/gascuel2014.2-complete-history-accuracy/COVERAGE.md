# Manuscript / Lean correspondence

**Research:** Claimed for the homogeneous binary class; the catalogue question is Partial.
**Formal status:** source-reviewed, uncompiled draft. No kernel or axiom-dependency verification is claimed.

Every numbered manuscript result has corresponding proof source and Palomar targets. The central limiting laws are included as actual `Filter.Tendsto` propositions, not only finite numerical checks. The generic filter critical-window lemma explicitly assumes `p→0`; the sequence and tree versions derive that fact from a finite scale limit, matching the manuscript's hypotheses.

## Model fidelity

`Tree` is a rooted full binary tree. `Obs T` has one Boolean per leaf; `Ext T` has one Boolean per internal vertex, including the degree-two root. `rawMass` multiplies the actual edge transition weights, and `jointMass = rawMass/2` applies the uniform root prior. For a one-leaf tree the root is observed and there is no hidden state.

`success` sums joint masses at the decoder's chosen hidden vector. `randomizedSuccess` sums a nonnegative, row-normalized convex combination. `edgeRecord` stores one XOR of endpoint states per edge. `edgeSuccess` counts exactly those hidden assignments with the predicted full record, including zero contribution for infeasible records. The edge encoding is proved injective with fixed leaf observations. Randomized edge-record estimators are also bounded explicitly.

No theorem assumes Fitch optimality, score-count correctness, or the probability recurrence as an external premise. Constructive minimum-extension proofs, regrouping of actual leaf-pattern sums, and the scaling identity establish that bridge.

## Exact correspondence

| Manuscript result | Canonical declarations | Scope |
|---|---|---|
| Theorem 1: maximum mass for every observed pattern | `Fitch.fitch_lower`, `fitch_attains`, `fitch_optimal`, `pointwise_map` | Actual finite compatible assignments; all `0≤p≤1/2`, including ties and endpoints |
| Theorem 1: optimal complete vertex recovery | `Exact.complete_history_optimal`, `randomized_history_bound` | Upper bound for every deterministic/randomized decoder, deterministic attainer |
| Theorem 1: topology independence and exact recurrence | `Exact.accuracy_score_formula`, `bayesValue_eq_accuracy`, `topology_independent` | Exact leaf-count reduction; recurrence is the definition of `accuracy` after its identification with actual Bayes success |
| Theorem 1: complete endpoint-change recovery | `Edges.edgeRecord_injective`, `complete_edges_optimal`, `randomized_edges_bound` | All edge indicators simultaneously; excludes event counts/times |
| Theorem 1: two-root formula | `ClosedForm.accuracy_closed_form` | Exact formula on `0≤p≤1/2`; denominator proved nonzero |
| Lemma 2: weighted score enumeration | `Enumeration.histogram_fold`, `score_sum`, `scorePolynomial_recurrence` | Classical Steel 1993 result re-proved; not claimed new |
| Lemma 2: associativity and shape invariance | `Enumeration.combine_assoc`, `fold_shape_independent` | Explicit pair algebra and recursive tree fold |
| Theorem 3: characteristic equation and root range | `Asymptotics.root_characteristic`, `root_bounds`, `root_positive`, `root_lt_one` | Positive root, including endpoint parameters |
| Theorem 3: global root gap | `Asymptotics.root_gap_identity`, `root_global_gap` | `(5/4)p²≤1−R≤5p²` |
| Theorem 3: accuracy sandwich and positivity | `Asymptotics.accuracy_bounds`, `accuracy_positive`, `accuracy_log_bounds` | `(1−p)R^k≤accuracy p k≤R^k` |
| Theorem 3: global log bounds | `Asymptotics.accuracy_global_log_upper`, `Limits.accuracy_global_log_lower` | `−2p−10kp²≤log accuracy≤−(5/4)kp²` |
| Theorem 3: finite error estimate | `Asymptotics.root_quadratic_bounds`, `root_log_error`, `accuracy_log_error` | `p≤1/10`, exact constants 20 and 3 |
| Corollary 4(i): complete finite critical window | `Limits.accuracy_critical_window`, `Main.flip_tends_zero_of_finite_scale`, `accuracy_sequence_window`, `tree_critical_window` | `exp(−5λ)`, arbitrary changing shapes; final tree target has no extra `p→0` hypothesis |
| Corollary 4(ii): consistency iff scale tends to zero | `Limits.accuracy_consistency_iff`, `Main.tree_consistency_iff` | Both directions, full parameter interval |
| Corollary 4(iii): vanishing iff scale tends to infinity | `Limits.accuracy_vanishing_iff`, `Main.tree_vanishing_iff` | Both directions, full parameter interval; no extra small-probability assumption |

The table uses `Module.declaration` for orientation. Canonical fully qualified names are `CompleteHistory.declaration`, and corresponding independent target names are `CompleteHistoryChallenge.declaration`.

## Index convention

The manuscript uses `n≥1` leaves. Lean uses `accuracy p k` for `k+1` leaves. Thus `k=n−1`, its finite error scale is `((k:ℝ)+1)*p²`, and its tree-sequence corollaries require `leaves (T k)=k+1`. This is an index shift, not a model change. The edge count is proved equal to `2*(leaves T−1)`.

## Handwritten or engineering boundaries

- The normalized probability interpretation of the product mass follows from the explicitly stated independent root/edge generative process. No separate probability-measure-library normalization theorem is supplied. The independent assignment checker verifies root-conditioned normalization in its finite audit.
- The Python program is not extracted from Lean. Its matrix powering and high-precision evaluation are checked independently; executable refinement and arithmetic/bit complexity are handwritten.
- Small displayed endpoint examples and the substitution `p_n=c/√n` are elementary applications of the formal recurrence/window; no separately named target is provided for every numerical instance.
- Historical attribution, literature completeness, and repository-audit claims are documentary, not formal theorems.
- There is no claim about heterogeneous channels, nonuniform priors, multistate models, uncertain tree parameters, or continuous-time mutation-event paths.

## Independent Challenge/Solution

The Challenge imports only Mathlib and copies the complete canonical `Defs.lean` definition block. It contains only the explicitly marked target placeholders. The Solution imports the proved library and supplies proof wrappers with byte-identical target headers; it does not import the Challenge. `sync_targets.py --check` checks both definitions and headers. The implementation and Solution have no source admissions or new axioms; that static statement is not a transitive kernel-axiom audit.
