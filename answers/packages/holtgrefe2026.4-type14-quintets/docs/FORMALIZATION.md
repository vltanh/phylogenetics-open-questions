# Formalization and verification

The [manuscript](paper.pdf) uses bottom indices 1, 2, 3. The [Lean library](../lean/TypeFourteen/) uses 0, 1, 2. Implementation declarations are in `TypeFourteenProof`. The [Solution](../lean/palomar/TypeFourteen/Solution.lean) exposes the corresponding names in `TypeFourteen`. The [v0.4 alignment](../lean/palomar/TypeFourteen/formalization.yaml) follows the [Comparator target order](../lean/palomar/TypeFourteen/comparator.json).

| Paper | Module | Declaration |
| --- | --- | --- |
| Theorem 1 | [Main](../lean/TypeFourteen/Main.lean) | `mixed_switch_masses_identify`, `quintet_reversal_balance` |
| Theorem 1 | [Masks](../lean/TypeFourteen/Masks.lean) | `five_injective`, `five_mixed` |
| Theorem 1 | [Display](../lean/TypeFourteen/Display.lean) | `five_laws`, `five_variation` |
| Theorem 2 | [Main](../lean/TypeFourteen/Main.lean) | `quartet_mixed_identification` |
| Theorem 2 | [Display](../lean/TypeFourteen/Display.lean) | `quartet_classification` |
| Theorem 3 | [Main](../lean/TypeFourteen/Main.lean) | `sextet_directional_mass_positive` |
| Theorem 3 | [Masks](../lean/TypeFourteen/Masks.lean) | `six_injective`, `six_extreme` |
| Theorem 3 | [Display](../lean/TypeFourteen/Display.lean) | `sextet_laws` |
| Theorem 3 | [Bounds](../lean/TypeFourteen/Bounds.lean) | `uniform_weight` |
| Corollary 4 | [Main](../lean/TypeFourteen/Main.lean) | `perturbed_witness_gap` |
| Corollary 4 | [Bounds](../lean/TypeFourteen/Bounds.lean) | `coupled_gap` |
| Proposition 5 | [Main](../lean/TypeFourteen/Main.lean) | `metric_witness_sign` |
| Proposition 5 | [Bounds](../lean/TypeFourteen/Bounds.lean) | `metric_difference` |
| Lemma 6 | [MSC](../lean/TypeFourteen/MSC.lean) | `triple_contrasts`, `middle_minimum`, `pair_contrast` |
| Theorem 7 | [MSC](../lean/TypeFourteen/MSC.lean) | `direction_identity`, `direction_recovery`, `both_ends`, `orientation_determined` |
| Theorem 8 | [Inverse](../lean/TypeFourteen/Inverse.lean) | `distinct_inverse`, `flat_signal`, `flat_inverse`, `effective_injective` |
| Theorem 9 | [Roles](../lean/TypeFourteen/Roles.lean) | `collinear` |
| Theorem 9 | [Partition](../lean/TypeFourteen/Partition.lean) | `true_point`, `true_assignment` |
| Theorem 9 | [Witness](../lean/TypeFourteen/Witness.lean) | `integral_test`, `outside_witness` |
| Theorem 9 | [Roles](../lean/TypeFourteen/Roles.lean) | `generic_roles` |
| Theorem 9 | [Partition](../lean/TypeFourteen/Partition.lean) | `role_recovery` |
| Corollary 10 | [Bounds](../lean/TypeFourteen/Bounds.lean) | `stable_direction`, `stable_end` |
| Theorem 11 | [Short](../lean/TypeFourteen/Short.lean) | `short_mixed`, `observed_tie`, `tied_delta`, `tie_order`, `short_reversal` |
| Theorem 12 | [ShortInverse](../lean/TypeFourteen/ShortInverse.lean) | `homogeneous_signals`, `homogeneous_inverse` |
| Theorem 13 | [Certificate](../lean/TypeFourteen/Certificate.lean) | `strict_drift`, `order_certificate`, `stable_certificate` |

## Scope of the verification

[Defs](../lean/TypeFourteen/Defs.lean) gives the independent switch law. [DisplayDefs](../lean/TypeFourteen/DisplayDefs.lean) encodes internal cuts as bit masks, removes trivial cuts and identifies a split with its complement. The five- and six-leaf laws sum switch probabilities over equal split sets. Theorem 1 identifies equality of the actual quintet laws and computes total variation over their common support. Theorem 2 treats the distinct quartet types by mixed split masses, the one-top law and the three-top constraint. The manuscript derives the reduction from the parent table and the sufficiency for larger top sets. Theorem 3 computes the witness probabilities. Corollary 4 uses the conditional success floor as an input in Lean. Its derivation on the rooted displayed tree and the metric interpretation in Proposition 5 are manuscript arguments.

[MSCDefs](../lean/TypeFourteen/MSCDefs.lean) specifies the conditional quartet probabilities, their mixtures, and the observed contrasts. The manuscript derives this table by conditioning on the coalescent along internal paths. Lemma 6 proves the contrast identities. Theorem 7 reads the isolated label at each end of an ordered top triple. Theorem 8 proves injectivity on the physical open cube after fixing the coordinate convention. Its heterogeneous and homogeneous cases use different denominators. The betweenness reconstruction and extraction of all intervals on a longer path use overlapping triples in the paper.

[RoleDefs](../lean/TypeFourteen/RoleDefs.lean) computes switch contributions by identifying every interval that separates the requested label pairs. This calculation drops the common quartet background, which cancels in each contrast. Theorem 9 proves collinearity at the true assignment, checks the finite integer certificate, transfers it to real coefficients and proves open dense separation on the six-label coordinates. The integer point lies outside the stochastic domain and tests polynomial nonidentity. The paper justifies covariance under relabeling and extends the certificate to larger paths by restricting to exchanged labels. Corollary 10 bounds the effect of perturbations of the contrasts for a fixed triple. The sign bound presupposes a nonzero signal.

[ShortDefs](../lean/TypeFourteen/ShortDefs.lean) forms the quartet marginals for the five-label network. Theorem 11 gives the tie criterion and the sign forcing distinct reversal laws, even against a competitor with different parameters. Theorem 12 gives the homogeneous inverse including positive denominators. Theorem 13 proves a sufficient order test without assuming a tie. The Lean stability bound takes entrywise errors for the single-top probabilities and an error of at most twice that size for the mixed difference. This latter bound follows from the triangle inequality.

## Local checks

The pinned Lake build, full proof declaration audit, target synchronization and manuscript dependency checks pass. The local Comparator replay passed with the Lean kernel, NanoDa and verified Con-Ron. The [Challenge](../lean/palomar/TypeFourteen/Challenge.lean) shares the definitions and contains the intentional theorem admissions. The library and Solution are audited independently of the Challenge. [Audit.lean](../lean/scripts/Audit.lean) uses `Lean.collectAxioms` on all local declarations, including private helpers, and permits only `propext`, `Quot.sound` and `Classical.choice`. It emits `.lake/route_deps.tsv` for comparison with the [paper proof routes](paper_routes.tsv).

Run from the package root with Python 3.10 or later and PyYAML for the metadata check.

```sh
python3 -B checks/verify.py
python3 -B checks/msc_oracle.py
cd lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B scripts/sync_targets.py --check
python3 -B scripts/update_metadata.py --check
```

With the Comparator tools installed, run from the Lean project root.

```sh
python3 -B ../checks/comparator.py .
```

The [switching checks](../checks/verify.py) compare exact displayed-tree laws on rational grids, the mixed and extreme split sets, the quintet inverse and the metric contrast. The [MSC checks](../checks/msc_oracle.py) compare the graph cuts with a rooted coalescent calculation. It processes branches up to the first merger and places the root in each spine interval. The tests cover equal and unequal inheritance, small positive internal lengths, reversed order, larger paths, the integer certificate, a physical witness, ambiguity of the area test and the five-label formulas.
