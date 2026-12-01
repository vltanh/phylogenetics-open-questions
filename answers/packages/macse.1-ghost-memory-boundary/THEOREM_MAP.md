# Paper–Lean correspondence

All names below are in `GhostMemory`. Challenge and Solution targets have identical statement text. Library and Solution proofs are source-reviewed and uncompiled.

| Paper claim | Concrete formal targets | Scope |
|---|---|---|
| Theorem 1: projected affine costs and concatenation | `score_projection`, `run_append`, `score_append` | Actual ghost/gap/residue projection, all histories and entering states. |
| Theorem 2: independent pair reachability | `private_event`, `run_program` | Literal private columns, arbitrary finite row counts and target state functions. |
| Theorem 2: exact residual equivalence | `continuation_iff` | Complete iff, including zero directional openings. |
| Theorem 2: exact state factors and lower bound | `canonical_card`, `memory_card_lower`, `positive_card`, `pair_card` | Minimal sufficient continuation memory; canonical vectors attain the bound via `optimalMemory`. No fixed-cell/runtime lower bound. |
| Theorem 3: nonghost boundary | `ordinary_reachable_iff`, `ordinary_no_strict_cycle` | Timestamp representation in both directions and explicit three-cycle exclusion. Ordinary shape cardinal enumeration is not formalized. |
| Theorem 4: finite-window insufficiency | `no_fixed_window` | Same-length histories, identical trailing window, different same-suffix increment. |
| Theorem 5: local costs plus affine component | `mergeScore_decomposition` | Arbitrary nonnegative history-independent move costs and token payload types. |
| Theorem 5: concrete recurrence lower bound and attainment | `bestMerge_le`, `bestMerge_attained`, `bestMerge_exact`, `profileMerge_exact` | Actual min-of-three recurrence over all literal profile interleavings; no optimizer correctness hypothesis. |
| Theorem 5: canonical recurrence states | `bestMerge_canonical` | Exact minimization invariant under canonical-equivalent entering states. |
| Theorem 5: fixed internal scores and cross-state count | `within_left_events`, `within_right_events`, `supported_card`, `cross_profile_card` | Intra-profile surviving event sequences preserved; positive cross-pair state factor `3^(p*q)`. |

## Implementation boundary

The Python solver implements canonical cross-state DP and traceback, with direct projected-score enumeration used independently for checking. Its refinement into Lean and machine-operation cost semantics are not formalized. The paper's elementary operation count follows by counting recurrence cells and transitions; it is not represented as a kernel-certified running-time claim.

The principal unresolved bridge is from biological FS+ semantics to the explicit ghost-transparent projection, not a hidden assumption inside a formal theorem.
