# Paper and Lean correspondence

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
The exported declarations are in namespace `GreedyAnchorsChallenge`; they
delegate to the identically named theorems in `GreedyAnchors.Main`.
Challenge definitions are copied verbatim from `Defs.lean`, and Solution imports
the proof library without importing Challenge.

| Paper statement | Lean target(s) | Exact correspondence |
|. |. |. |
| Theorem 1, length-one regime | `length_one_feasible` | Constant-zero map for arbitrary sequence families of length ≤1 and arbitrary unit equality requests. The all-accepted observation is an explanatory consequence, not an additional numbered theorem. |
| Lemma 2, literal restrictions | `sequence_short`, `requested_crosses_sequences` | Length bound on actual sequence lists; distinct owners of the two positions of every requested fragment. Unit length is built into `Fragment`. |
| Lemma 2, finite enumeration and counts | `anchorPrefix_spec`, `reduction_sequence_count`, `reduction_residue_count`, `reduction_input_length` | All directed incidences explicitly enumerated; exact counts in terms of `n` and list length `d`. The paper's `d=2m` is ordinary undirected-edge counting. |
| Theorem 3, exact consistency | `feasible_iff_independent` | Existence of a strictly ordered literal-sequence column map is equivalent to independence for every selected vertex set. |
| Theorem 3, width bound | `three_column_realization` | Explicit natural-number columns bounded above by 2, with all within-sequence inequalities and requested equalities. |
| Lemma 4, prefix | `feasible_list_accepted` | Generic jointly feasible union is accepted in full from any initial feasible subset; `anchor_prefix_accepted` applies it to the explicit copying prefix. |
| Theorem 5, full state simulation | `full_scan_simulation` | Equality of the entire accepted set with copying anchors plus the ordered greedy independent set, for every vertex list. |
| Theorem 5, finite target membership | `canonical_target_equivalence` | Unconditional finite graph-to-sequence reduction with internally constructed prefix, canonical vertex order, and target acceptance. |
| Theorem 5, every intermediate state | `anchor_subset_three_columns`, `full_scan_three_columns` | Before the copying prefix finishes, use the first target for its accepted subset of anchors. Afterward, instantiate the second target with each arbitrary vertex-prefix list. `fragmentScan_append` identifies these with the states of the complete scan. |

## Deliberate external boundary

The unnumbered **P-completeness consequence** applies the established hardness
of ordered greedy independent-set membership to the concrete finite simulation.
The paper explains the logarithmic-space output enumeration and a polynomial
consistency algorithm. Machine encodings, complexity classes, closure under
reductions, and Cook's source hardness theorem are not formalized in Lean.
They are explicitly cited and are not replaced by custom axioms, an assumed
reduction, or a theorem that merely repeats the desired conclusion as a hypothesis.

All other claims about empirical checks refer to `checks/results.json`, not
Lean theorems. No statement says that finite enumeration establishes the
unrestricted mathematical result.
