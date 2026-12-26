# A rigid optimal reticulation-visible orchard network

**Partial answer to `markin2019.1`.** A reticulation-visible orchard optimum on five leaves admits no ordering sequence separating its common cluster. A different separated optimum exists for every nonnegative integer weight pair. For positive RF error weight every nearest display in any optimum retains every consensus cluster on these inputs. The same phenomena occur at every larger leaf count.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. Lean proves the obstruction, the sharp weighted minimum min(4wₑ, 2wᵣ), its attainment by a separated visible network and consensus for every nearest embedding when wₑ > 0 on the specified five-leaf inputs. The extension by grafting is a manuscript argument.

The [paper](docs/paper.pdf), [Lean proofs](lean/VisibleObstruction/Main.lean), and [literal graph certificates](checks/witness.json) describe the same result.

## Result and scope

The three input trees are

```text
Q1 = ((b,c),(d,(a,e)))
Q2 = ((b,c),(e,(a,d)))
Q3 = (c,(b,(e,(a,d))))
```

They share `C = {a,d,e}`. The explicit network displays all three, is reticulation-visible and orchard, and uses the minimum possible two reticulations. Nevertheless, it has no bridge whose downstream leaf set is `C`, and it has no eligible reticulation-ordering path with two or more vertices. Every source ordering sequence therefore leaves it unchanged, up to names of internal vertices.

For **all nonnegative integer weights**, the exact minimum over planted binary networks on these taxa is

\[
\min_M\left(w_e\sum_{i=1}^{3}\min_{T\text{ displayed by }M}\mathrm{RF}(Q_i,T)+w_r r(M)\right)
=\min(4w_e,2w_r).
\]

The two-reticulation witness attains `2*wr`; the middle input tree, treated as a network, attains `4*we`. The witness is optimal exactly when `wr ≤ 2*we`. The source assumes positive integer weights, a special case of this statement.

The separated competitor has a bridge from vertex 3 to vertex 5. The parent of reticulation 4 places b relative to c and the bridge. The parent of reticulation 8 places a within the cluster. An arbitrary rooted binary tree grafted at c preserves the RF distances, bypasses and rigidity.

For positive error weight, inserting a missing consensus cluster into each decoder output would strictly improve any violating optimum. The lower bound applies even to the resulting arbitrary clade families.

Reordering fails for an optimal reticulation-visible orchard network. The existence and nearest-display conclusions hold on the displayed family. Their generalizations to arbitrary inputs remain open.

## Why the proof works

The graph has 14 vertices and 15 arcs. Its two reticulations dominate labelled leaves, and an explicit six-step cherry/reticulated-cherry reduction proves the orchard property. All four switchings are computed from those literal arcs; the three selected inputs have RF matrix `[[0,2,4],[2,0,2],[4,2,0]]`.

There are four candidate arcs that could separate `C`; an explicit undirected bypass excludes each. The only vertices with reticulation children are `3,4,7`, and no tree arc joins two of them. The source's complete path-permutation operation therefore has no nontrivial first step. This excludes whole sequences, not merely one selected local move.

The weighted lower bound is independent of the finite witness computations. A graph with `k` binary reticulations has at most `2^k` switchings. With no reticulation, the triangle inequality for the two endpoint inputs forces RF error at least four. With one reticulation, two of the three selected embeddings coincide, and the triangle inequality forces error at least two. With two or more reticulations, the reticulation penalty is already at least `2*wr`. The proof permits arbitrary decoder outputs, so it does not assume any unproved binary-cluster cardinality property. Finite minimization then gives the original nearest-embedding objective.

## Paper–Lean correspondence

All names below are in namespace `VisibleObstruction`; the Palomar targets repeat their signatures in `VisibleObstructionChallenge`.

| Paper result | Main declarations | Module |
|---|---|---|
| Lemma 1: validity, visibility, all four displays, common cluster | `witness_valid`, `witness_reticulation_visible`, `exactly_two_reticulations`, `witness_not_tree_child`, `witness_display`, `witness_displays_inputs`, `common_cluster_in_inputs`, `distinct_inputs`, `input_rf_distances` | `Graph.lean` |
| Lemma 2: no separating bridge and no reordering sequence | `witness_not_separated`, `no_long_order_path`, `all_order_sequences_fixed`, `no_separated_reordering` | `Graph.lean` |
| Proposition 3: orchard property | `orchard_states_valid`, `orchard_complete_reduction`, `witness_is_orchard` | `Orchard.lean`, `Main.lean` |
| Lemma 4: switching capacity and metric bounds | `display_count_bound`, `rf_triangle`, `zero_bit_error_lower`, `one_bit_error_lower` | `Graph.lean`, `MetricCapacity.lean` |
| Theorem 5: exact minimized objective and threshold | `networkCost_attained`, `exact_network_optimum`, `source_optimal_iff`, `at_least_two_reticulations` | `Main.lean` |
| Corollary 6: failure of the source structural extension | preceding results, `unit_weight_counterexample` | `Main.lean` |
| Theorem 7 | `separated_optimum`, `consensus_nearest` | `Main.lean` |

The graph representation, switching deletion, reachability, bridge condition, visibility and reordering are defined in `Defs.lean`. Reachability matrices are certified in both directions by literal directed paths and reflexive/transitive closure conditions. Orchard reductions delete actual arcs and suppress actual vertices; isolated suppressed vertices are excluded from the active graph. The reordering relation allows invalid target graphs, which enlarges the source operation; excluding even that larger relation suffices.

## Verification

The graph checker compares the arc sets and path tables with independent traversal, pruning and suppression. It tests bridge deletion, visibility and orchard reduction. The source checker compares the independent definition modules and target signatures.

```sh
python3 checks/verify.py
python3 checks/verify_source.py
python3 checks/build_submission.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake comparator --config=palomar/VisibleObstruction/comparator.json
```

The [research log](docs/research-log.md) gives the source conventions and literature search. See the [local verification guide](submission/README.md) for package paths.

Apache-2.0. See `LICENSE`.
