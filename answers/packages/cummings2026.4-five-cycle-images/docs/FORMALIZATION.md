# Proof correspondence

The [paper](paper.pdf) treats exact CF probabilities. Its maps use positive finite coalescent lengths, interior inheritance probabilities, and one taxon per vertex of a binary five-cycle. The proof library is in namespace `FiveCycleImages`. Each target below is exported by [Solution](../lean/palomar/FiveCycleImages/Solution.lean) in namespace `FiveCycleImagesChallenge`.

| Manuscript | Lean declarations | Mathematical scope |
| --- | --- | --- |
| Theorem 1 | `pendant_B_image`, `hybrid_arc_image`, `next_arc_image`, `pendant_C_image`, `central_arc_image` | The forward image satisfies the reduced test. Each passing vector has a unique preimage in the effective domain, and conversely. |
| Proposition 2 | `full_image` | The explicit inverse affine map expands reduced observations into the original probability space. The test includes reconstruction equality, and the reflection is an involution. |
| Lemma 3 | `effective_physical`, `physical_effective` | Both compositions of the physical and effective coordinate changes are identities on their respective domains. |
| Theorem 4 | `visible_image` | Exact full-vector membership and uniqueness in the open physical cube, including every reflected reading. Clearing denominators for quantifier-free polynomial signs is a manuscript argument. |
| Proposition 5 | `strict_forced` | For the forward table with nonnegative inheritance and nonnegative physical coordinates X and Z, passing the test is equivalent to interior membership. This includes every face of the closed visible cube. |
| Proposition 6 | `window_of_fits`, `only_root` | Each full model passes its strict polynomial tests and excludes competing tests. The comparison uses the root index in the chosen order, with the central root fixed under reflection. |
| Theorem 7 | `root_separated` | Continuity of the polynomial signs excludes the closure of the union of the other root images for a given semidirected order. |
| Lemma 8 | `crossing_minimum` | The crossing resolution has strictly least probability for the stated interior mixture of two resolved quartet laws. |
| Proposition 9 | `unique_hybrid`, `order_unique` | Strict minima except at the hybrid force agreement with the omitted label giving tied minima. Two ordinary triples force the order up to reversal under weak crossing inequalities. |
| Proposition 10 | `labeled_neighborhood` | Strict quartet and root signs on a real observation force the hybrid, order and root of every nearby compatible model. |
| Proposition 12 | `box_risk` | Independent observations per coordinate, bounded in the unit interval with the indicated means, give a simultaneous error bound if the error event is excluded on the box. |

## Definitions and external inputs

[Defs](../lean/FiveCycleImages/Defs.lean) gives the reduced rows including the effective variables of the proof. [FullDefs](../lean/FiveCycleImages/FullDefs.lean) uses `Fin 15` with zero-based indices for Table 1. The `reduce` functions give the listed observation coordinates. The `expand` functions are the inverse affine maps at zero affine constraints. [Affine](../lean/FiveCycleImages/Affine.lean) checks their compositions on reduced vectors. Requiring reconstruction equality on a full observation is equivalent to requiring the affine equations of the Appendix.

[PhysicalDefs](../lean/FiveCycleImages/PhysicalDefs.lean) uses `Visible.d`, `t`, `l`, `x`, `z` for the paper's physical tuple D, t, l, X, Z in the direct reading order. Reflected cases use the same reading orientation for the tuple and the paper's renaming for reporting archive variables. The central row has the same archive index in either reading. At X equal to zero in the central row, Lean's total division sends the ratio with zero numerator and denominator to zero. This agrees with the polynomial extension X times the cube of D times y. The second coordinate is then zero and fails the test.

[BarrierDefs](../lean/FiveCycleImages/BarrierDefs.lean) uses `Signals.s`, `mass`, `left`, `mid`, `center`, `delta`, `excess` for s, N, T, R, J, Δ, W. [Polynomial](../lean/FiveCycleImages/Polynomial.lean) derives their evaluations from the effective maps and explicit inverse coordinates. [Signs](../lean/FiveCycleImages/Signs.lean) proves the signs by positivity and power comparisons.

The correspondence between the archived stochastic maps and the affine expansions is verified by symbolic arithmetic in [verify.py](../checks/verify.py), including direct comparison to the Lean vectors. [Kingman enumeration](../checks/kingman.py) independently derives the archived CF polynomials. These checks lie outside Lean. [Separation](../lean/FiveCycleImages/Separation.lean) combines strict crossing gaps with the polynomial signs. `quartet` in PhysicalDefs uses the omitted label as the row, then pairs the first remaining label with each of the others in order. The middle column is the crossing split on rows retaining A. Theorem 11 uses the biological interpretation of these margins and continuity at the boundary to assemble the labeled conclusion. The [interval rule](../src/certify.py) encloses all sign evaluations using rational arithmetic. Its deterministic guarantee is an input to the formal risk theorem. Interval convergence and eventual almost sure recovery are manuscript deductions.

## Verification

The [signature check](../checks/sync_palomar.py) compares Challenge and Solution, Comparator order and the list of audited modules. The [declaration audit](../lean/scripts/Audit.lean) covers the proof library and Solution. The [paper routes](paper_routes.tsv) agree with the dependencies in `.lake/route_deps.tsv` for the mapped statements. [Metadata](../lean/palomar/FiveCycleImages/formalization.yaml) records the independent kernel replay.
