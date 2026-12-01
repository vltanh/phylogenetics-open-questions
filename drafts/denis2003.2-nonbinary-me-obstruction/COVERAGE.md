# Paper–Lean correspondence

Every listed formal statement uses the same hypotheses and finite definitions as the corresponding numbered paper result. Each is exported independently to Challenge/Solution. The pinned build, enforcing axiom audit and all 18 Comparator targets have passed.

| Paper | Formal targets | Scope |
| --- | --- | --- |
| Lemma 1 | `fitStar_spec`, `fitStar_total`, `fitBinary_spec`, `fitBinary_total` | Actual WLS minimizers, uniqueness and exact total scores for arbitrary real observations and positive pair variances. |
| Theorem 2 | `full_quartet_classification`, `star_safe_iff` | All four quartet candidates, including exact strict inequalities and the safe-star cone. The reciprocal triangle inequalities are the paper's scalar restatement obtained by dividing its polynomial conditions by the positive product of the three variance sums. |
| Theorem 3 | `ordered_star_safe_iff`, `weight_range_safe`, `family_range_sharp` | Exact object-weight inequality; sharp range in polynomial form `(a+d)^2 ≤ 16ad`. The displayed radical is the positive root of `R²−14R+1=0`. |
| Theorem 4 | `positive_family`, `arbitrarily_small_multiplier`, `rational_witness` | Explicit fitted branch formulas, actual minimizing property, positivity, strict total-length undercut, all-parameter and rational claims. |
| Theorem 5 | `positive_grafted_obstruction` | Arbitrary finite supported-cut decorations, exact aggregate weights, actual global minimization, positivity and strict total gap. |
| Theorem 6 | `witness_score_identity`, `witness_score_robust`, `witness_score_boundary` | Exact contrast, open sup-error score radius and attaining boundary. |
| Theorem 7 | `constrained_loss_gap`, `nonnegative_binary_witness` | Actual nonnegative least-squares minimization on both wrong binary refinements of the rational witness; zero fitted internal edges permitted. |

## Model boundary

The quartet models are literal finite path-incidence matrices. General decorations are finite cut columns supported inside one of four blocks. The proof neither assumes the score formula nor assumes that the proposed vector minimizes: normal equations are explicitly checked and a general squared-loss identity proves global minimization. Quartet path matrices are explicitly proved injective.

The graft theorem's formal loss uses ordered pairs, including a zero diagonal. For these symmetric cut data it equals twice the paper's initial unordered-pair loss, hence has the same minimizers; this convention is explicit in the paper. The polynomial cone and range inequalities are the formal statements; reciprocal and radical expressions in the paper are algebraic restatements, not separately exported bridge lemmas.

The paper's standard correspondence from compatible cuts to an arbitrary reduced tree, and injectivity of that general tree's path matrix, are background graph interpretation outside the Lean language. The all-order graph family is described constructively in the paper and tested with literal independent paths; no new graph theorem is used as an unexplained formal axiom. Probability limits, the Python implementation and literature-priority assertions are not formalized.

## Validation distinction

The Challenge imports only the three theorem-free definition modules, sharing exactly the objects used by the proof library. This avoids distinct generated match-helper constants from duplicating finite matrix definitions. Solution target types match the Challenge byte-for-byte and call the full proof library. All 62 original library theorem signatures and mathematical definition bodies are preserved. Pinned builds pass; the enforcing audit checks 227 declarations with only `propext`, `Classical.choice` and `Quot.sound`. Comparator checks all 18 targets, with NanoDa and Lean default kernels accepting the exported proofs. Challenge holes are deliberate and excluded from the proof-library audit.
