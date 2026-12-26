# Mathematical and source review record

## What was checked

The problem-owning agent checked the finite observation model, interval parameterization including degenerate endpoints, posterior orientation, product inequalities, coordinate rounding, the equal-product criterion, positive high-support inputs, rational threshold encoding, and square/nonsquare Product Partition cases. The coordinating agent reviewed the reduction, continuous-domain NP membership and the paper/formalization boundary. A separate problem-owning agent completed an independent mathematical and source review of Products, Bounds, Observation and Intervals and found no substantive gap. The review checked the rational square/nonsquare branch, the fixed NO posterior, high-support scaling, example endpoints and the feasible-interval argument. It requested explicitly stating n ≥ 1 before taking the maximum input integer; this was corrected in Theorem 3.2.

Independent exact rational checks in `checks/verify.py` recompute species likelihoods directly from latent gene-topology sums instead of trusting the optimized formula. Current passing counts:

| Check | Cases |
| --- | ---: |
| Finite observation channels | 164 |
| Reduction vertex posteriors | 37,448 |
| Positive-integer Product Partition instances | 1,364 |
| Nonvertex high-support completions | 22,620 |
| Additional vertices for supports down to 1/3 | 9,360 |
| Additional interior low-support completions | 680 |
| Meet-in-the-middle versus exhaustive optimum | 104 |

The example endpoints are exactly `169/234` and `169/225`. These computations check implementation consistency and common algebra errors; they do not replace general proofs.

## Pinned API inspection

Source review used Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, the exact dependency pin. Signatures inspected include `Finset.prod_le_prod₀`, `Finset.one_le_prod₀`, `Finset.prod_pos`, `Finset.prod_filter`, `Finset.prod_mul_distrib`, `Finset.prod_div_distrib`, `Finset.exists_max_image`, `div_le_div_iff_of_pos_left`, `div_div_div_cancel_right₀`, `mul_div_mul_left`, `sq_le_sq₀`, `sq_lt_sq₀`, `sq_nonpos_iff`, `Function.update_of_ne`, `Function.update_self`, `Real.log_neg` and `Real.exp_log`.

The shared definitions are explicitly noncomputable because real division and the real linear order use noncomputable instances in the pinned source. A source-review pass caught and corrected the missing section marker before packaging.

The source review checked that continuous-to-vertex reduction is proved by actual coordinate affinity, that scalar support semantics are realized by explicit binary channels, and that the reduction computes the actual three likelihoods before cancellation. All feasible-interval endpoints are explicit; the target conclusion is not assumed as a hypothesis.

## Exact correspondence

`lean/scripts/sync_submission.py` checks literal equality of the definitions and theorem headers and regenerates the complete standalone Solution from the proof library. The independent Challenge imports only Mathlib and has 28 intentional target placeholders. The Solution also imports only Mathlib and contains all required proofs. No Challenge-to-Solution or Solution-to-Challenge import is permitted.

The source admission audit and official v0.4 metadata schema validation are separate from Lean. The source package includes a future transitive axiom audit and a comparator configuration permitting only `propext`, `Quot.sound`, and `Classical.choice`.

## Remaining machine checks

No Lean compiler, kernel, axiom audit, Palomar Comparator, or NanoDa run has occurred. Source review cannot establish successful elaboration. Complete scripts are supplied, and compile/API repairs may still be needed. There is no independent human proof or novelty review. The paper's conventional binary-encoding, NP-completeness and program-complexity deductions are not formalized as complexity classes in Lean.

## Paper and package checks

The six-page PDF was built with two LaTeX passes, checked for unresolved references, and visually reviewed page by page. No clipped text, unresolved citations or overflow was found. Metadata validates against the official v0.4 schema. The deterministic archive includes the parent repository license. All these checks remain source/document checks; none invokes Lean.
