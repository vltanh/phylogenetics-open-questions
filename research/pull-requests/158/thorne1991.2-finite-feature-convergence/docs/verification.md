# Verification report

**Status: agent-reviewed complete source draft, uncompiled.** No Lean invocation, kernel check, Comparator run, NanoDa check, or executed axiom inventory is claimed. This follows the user's request that compilation was unnecessary. The package is prepared for those later checks.

## Mathematical and source review

The authoring agent reviewed the concrete model and all proof drafts. An independent agent reviewed the literal ancestral-link/F81 bridge, consumption/count recovery, compactification, tie rank, and finite-chain logic. The parent agent inspected the pinned Mathlib source APIs, independently ran the rational checks, compared every numbered paper result and argument with the source, and visually inspected all seven PDF pages. No human review or external source-author endorsement occurred.

The source API review used Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, exactly the pinned manifest commit. Relevant inspected APIs included symmetric-power cardinalities, finite extrema, finite-cardinality injection bounds, natural binomial symmetry, exponential power identities, compact maxima, and continuity automation. This reduces obvious source/API mismatches but cannot replace elaboration.

## Paper-to-source mapping

| Paper | Main source declarations | Argument checked |
| --- | --- | --- |
| Theorem 1 | `raw_feature`, `counts_recovered`, `history_feature_budget`, `equal_features_equal_likelihood` | Local F81 division, raw block products, two consumption identities. |
| Corollary 2 | `realized_nonempty`, `realized_card_bound`, `jc_feature_collapse`, `realized_jc_card_bound` | Slack-count multiset injection; uniform identity-weight collapse. |
| Theorem 3 | `rational_reparametrization`, `finite_time_in_square`, `interior_time_inverse`, `square_score_continuous`, `square_profile_attained` | Exponential power identities, positive denominator, compact square. |
| Proposition 4 | `one_mismatch_likelihood`, `one_mismatch_strict_improvement`, `actual_history_tie` | Literal one-block raw likelihood and positive improvement; distinct concrete histories. |
| Theorem 5 | `canonical_termination`, `tkf_termination`, `tkf_terminal_alignment`, `jc_termination` | Profile/rank strict relation, finite pigeonhole contradiction, fixed representatives. JC conclusion is stated at feature level. |
| Proposition 6 | `certified_improvement`, `certified_change_bound`, `certified_stop` | Certified global error implies true-profile progress or two coordinate-gap bounds. |
| Corollary 7 | `global_from_profiles`, `tkf_global_optimum` | Finite maximum of attained profiles and the literal likelihood bridge. |

The paper's algebraic count arguments are proved rather than hidden in abstract hypotheses. The generic iteration lemmas have abstract score assumptions, but the concrete TKF theorems supply the source likelihood factorization, feature finiteness, and attained profiles. The Python implementation and its runtime are explicitly outside the formal claim.

## Source synchronization audit

`scripts/sync_palomar.py --check` confirms:

- All six library modules match the independent inlined Solution replay.
- Challenge and Solution import only Mathlib; neither imports the other or the proof library.
- The concrete definitions are copied from the theorem-free definitions module.
- All 25 targeted theorem signatures agree exactly between library, Challenge, and Solution.
- Comparator names 26 concrete definitions in addition to the theorems.
- All 66 library theorem declarations and the Solution have no `sorry`, `admit`, custom `axiom`, `unsafe`, `native_decide`, or `run_tac` escape.
- The 25 deliberate theorem holes occur only in Challenge.

The machine-readable [source-audit.json](../checks/source-audit.json) records these checks and explicitly sets every Lean/kernel/Comparator execution flag to false. The axiom list in metadata is the permitted expected standard set, not a measured inventory. `lean/Audit.lean` prepares `#print axioms` commands for later execution.

## Independent exact arithmetic

The check program uses two different combinatorial implementations: direct ancestral-block enumeration and an `M/I/D` feature grid with a previous-deletion bit. Raw likelihoods multiply local factors; grouped likelihoods use the six-count formula independently. The run includes all pairs of binary words of lengths at most three, plus six selected DNA pairs with lengths up to four.

| Check | Recorded count |
| --- | ---: |
| Sequence pairs | 231 |
| Distinct literal histories enumerated | 7,919 |
| Exact raw/factored likelihood comparisons | 95,028 |
| Feature representatives checked | 2,235 |
| Canonical exact finite-grid runs | 2,235 |
| Certified improving steps checked | 1,537 |
| Literal one-mismatch strict improvements | 9 |
| Distinct universally tied `AA → A` histories | 2 |

The finite optimizer domain is exactly `{0,1/4,1/2,3/4,1}²`. These grid runs test the finite iteration mechanism; they do not compute the continuous square's profile maxima. Likelihood comparisons additionally use nonuniform positive frequencies, several rational rate ratios, and boundary points. The largest observed run had two changes; this is descriptive finite evidence, not a claimed improved worst-case bound.

The parent agent independently reran the exact arithmetic and obtained the same report. Optional repetitions were stopped once the concrete model risk was checked.

## Metadata and artifact checks

`checks/package_audit.py` validates metadata against the included official v0.4 schema snapshot, checks complete coverage of the 25 Comparator targets by the paper map, checks dependency pins, and checks the independent-computation report. It does not invoke Lean. The paper was compiled twice by pdfLaTeX without overfull boxes or undefined references, rendered by Poppler, and all pages were visually reviewed.

## Remaining validation boundary

Lean elaboration may still reveal source errors. Before describing this as kernel-verified or a completed formal registry acceptance, run the pinned build, axiom audit, and Comparator. Resolve any failures, regenerate the independent sources and archive, and update the status honestly. The question remains open for the original unspecified numerical fitting/tie procedure, for arbitrary jointly refitted base frequencies/rate ratios, and for parameter-convergence claims beyond the stated stopping method.
