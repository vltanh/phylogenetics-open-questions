# Paper / Lean correspondence

The paper and Lean draft use the same model: three states, a complete binary
tree of height `n`, identical channel retention `theta` on every edge, exact
leaf states, literal Fitch intersections/unions, and uniform root tie breaking.
The final theorem quantifies over every natural height, including zero.

There are twelve numbered theorem/proposition/lemma/corollary statements in the manuscript.
The independent Palomar interface exposes 26 targets covering them and their
probability-model prerequisites.

| Paper statement | Lean declarations | Correspondence |
| --- | --- | --- |
| Theorem 1: uniform reconstruction | `uniform_signal`, `three_state_reconstruction` | For algebraically specified equilibrium data and `0 < theta <= 1` with `theta * kappa > 1`, gives a positive bound valid at every height of `treeLaw`. |
| Proposition 2: exact recurrence and accuracy | `fitch_is_literal`, `merge_reduction`, `treeLaw_eq`, `accuracy_formula` | Derives the five-coordinate recurrence from finite subset sums and the actual edge channel, then identifies the exact-leaf orbit and uniform-tie accuracy. |
| Lemma 3: invariant region and signal bound | `good_next`, `trajectory_good`, `signal_next_lower` | The physical region and inequalities are invariant; `L(next m) >= (theta/12) L(m)`. |
| Proposition 4: equilibrium and positive signal multiplier | `equilibriumData_exists`, `equilibrium_fixed`, `perron_identities` | Existence of the algebraic data, a physical fixed point, the weighted linear coefficient identities, and `1 < kappa <= 2`. |
| Lemma 5: uniform blind attraction | `neutral_entry`, `ratio_contraction`, `neutral_total_contract`, `blind_uniform_bound` | Explicit base-coordinate error at most `200 (99/100)^n` after `n+1` blind steps, uniformly over the invariant region. |
| Lemma 6: finite perturbation bound | `next_close`, `iterate_close`, `blind_close` | Supremum coordinate distance grows by at most `32^K`; removing the signal initially changes the message by at most `L`. |
| Lemma 7: local signal growth | `local_signal_growth`, `local_signal_nondecrease` | Quantified lower bound `(theta*kappa - 20*epsilon)L`, with the stated neighborhood and small-signal hypotheses. |
| Lemma 8: elementary persistence | `scalar_persistence_explicit` | The explicit positive bound `min(M^K L_0, M delta)` under the paper's multiplicative and small-signal conditions. |
| Proposition 9: exact finite certificate | `Tube.certificate_valid` | Checks all 117 rational frames, transitions and accuracy bounds; generic `PolynomialBox.normalized_certificate` proves the coefficient test sound for every real box input. |
| Theorem 10: interval accuracy | `parameter_interval_accuracy` | Only interval membership and natural height are hypotheses. The literal actual trajectory is proved to stay in the certified successive frames. |
| Corollary 11: rational sufficient condition | `rational_reconstruction` | For every `19/25 <=theta <=1`, proves a positive advantage at every height by combining the interval theorem and the algebraic theorem. |
| Corollary 12: below-boundary and critical reconstruction | `linear_boundary_not_necessary`, `critical_accuracy` | Exact algebraic isolation gives `80/61 <kappa <25/19`; the left endpoint is below linear criticality and the old critical point is in the certified interval. |

## The bridge to exact observations

`treeLaw` is defined recursively from `leafLaw`, the independent edge transport,
and the 49 ordered Fitch-set pairs. Its recurrence is the finite conditional
probability law of the paper's experiment. `merge_reduction` and `treeLaw_eq`
prove the coordinate representation rather than taking it as an assumption.

The hypotheses of `three_state_reconstruction` specify only the algebraic
constants, the physical channel interval, and the strict supercritical
inequality. They contain no persistence, limiting-accuracy, or orbit-entry
assumption. `uniform_signal` proves those required steps by looking back a
fixed number of generations, using blind attraction and perturbation control,
and then applying the scalar barrier lemma.

## Explicit verification boundaries

The displayed decimal intervals are checked by exact rational arithmetic in
`checks/verify.py`. The formal theorem uses the defining algebraic equations;
it has no decimal approximation hypothesis. The linearization matrix is the
linear part of the explicit polynomial recurrence; the Lean proof uses its
coefficient identities, without a separate calculus-library Jacobian theorem.

The main mathematical claims have source proof drafts. They have not been
compiled or replayed by Lean's kernel, so elaboration errors may remain.
Implementation and Solution source must contain no admitted proofs or added
axioms; the independent Challenge intentionally contains proof placeholders.
Statement synchronization and source scans do not replace kernel verification.

The critical equality case at the linear boundary is now covered. No true
sharp global threshold, below-transition nonreconstruction theorem,
arbitrary-weight theorem, irregular-cutset theorem or convergence theorem
is represented as established.

## Continuation certificate correspondence

`TubeDefs` translates the same four normalized coordinates into executable
rational list polynomials. `eval_nextPolys` and `eval_transformedPolys` prove
their real evaluations agree exactly with the stochastic recurrence.
`PolynomialBox` proves normalization preserves evaluation and that the sum of
absolute weighted coefficients bounds every real point in the box.

`TubeData` contains exactly the rational data in `checks/tube_certificate.json`;
`sync_tube_data.py --check` compares them byte-for-byte after deterministic
serialization. `certificate_valid` is a finite decidable arithmetic proof
script, not a new axiom or an external-oracle assumption. The generic
soundness proof and induction in `certified_trajectory` connect its result to
the actual all-height orbit. The Lean proof script remains unexecuted; the
independent Python fraction checker has executed all certificate checks.
