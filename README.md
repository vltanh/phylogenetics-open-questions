# A rigid optimal reticulation-visible orchard network

**Partial answer to `markin2019.1`.** This directory gives a five-leaf, two-reticulation counterexample to extending the **reticulation-reordering conclusion** of Markin and Eulenstein's Theorem 13 and Corollary 14 from tree-child networks to reticulation-visible networks. The example is also orchard. It is globally optimal for the original weighted Robinson–Foulds objective when `wr ≤ 2*we`, including positive unit weights, yet no sequence of the source reordering operations can separate its common input cluster.

The [paper](docs/paper.pdf), [Lean proof drafts](lean/VisibleObstruction/Main.lean), and [literal graph certificates](checks/witness.json) describe the same result. The Lean files have been reviewed as source and compared with the paper; **they have not been compiled or kernel-checked**. The proof modules and Solution contain no admissions. Only the standalone Challenge has its 21 deliberate target holes.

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

This settles one specific structural extension asked about in the [original paper](https://doi.org/10.4230/LIPIcs.WABI.2019.12). The general existence of a separated optimum (weak Pareto) and the property concerning consensus clusters in every nearest embedding remain open here. No minimality in the number of leaves is claimed.

## Why the proof works

The graph has 14 vertices and 15 arcs. Its two reticulations dominate labelled leaves, and an explicit six-step cherry/reticulated-cherry reduction proves the orchard property. All four switchings are computed from those literal arcs; the three selected inputs have RF matrix `[[0,2,4],[2,0,2],[4,2,0]]`.

There are four candidate arcs that could separate `C`; an explicit undirected bypass excludes each. The only vertices with reticulation children are `3,4,7`, and no tree arc joins two of them. The source's complete path-permutation operation therefore has no nontrivial first step. This excludes whole sequences, not merely one selected local move.

The weighted lower bound is independent of the finite witness computations. A graph with `k` binary reticulations has at most `2^k` switchings. With no reticulation, the triangle inequality for the two endpoint inputs forces RF error at least four. With one reticulation, two of the three selected embeddings coincide, and the triangle inequality forces error at least two. With two or more reticulations, the reticulation penalty is already at least `2*wr`. The proof permits arbitrary decoder outputs, so it does not assume any unproved binary-cluster cardinality property. Finite minimization then gives the original nearest-embedding objective.

## Paper–Lean correspondence

All names below are in namespace `VisibleObstruction`; the Palomar targets repeat their signatures in `VisibleObstructionChallenge`.

| Paper result | Main declarations | Module |
| --- | --- | --- |
| Lemma 1: validity, visibility, all four displays, common cluster | `witness_valid`, `witness_reticulation_visible`, `exactly_two_reticulations`, `witness_not_tree_child`, `witness_display`, `witness_displays_inputs`, `common_cluster_in_inputs`, `distinct_inputs`, `input_rf_distances` | `Graph.lean` |
| Lemma 2: no separating bridge and no reordering sequence | `witness_not_separated`, `no_long_order_path`, `all_order_sequences_fixed`, `no_separated_reordering` | `Graph.lean` |
| Proposition 3: orchard property | `orchard_states_valid`, `orchard_complete_reduction`, `witness_is_orchard` | `Orchard.lean`, `Main.lean` |
| Lemma 4: switching capacity and metric bounds | `display_count_bound`, `rf_triangle`, `zero_bit_error_lower`, `one_bit_error_lower` | `Graph.lean`, `MetricCapacity.lean` |
| Theorem 5: exact minimized objective and threshold | `networkCost_attained`, `exact_network_optimum`, `source_optimal_iff`, `at_least_two_reticulations` | `Main.lean` |
| Corollary 6: failure of the source structural extension | preceding results, `unit_weight_counterexample` | `Main.lean` |

The graph representation, switching deletion, reachability, bridge condition, visibility and reordering are defined in `Defs.lean`. Reachability matrices are certified in both directions by literal directed paths and reflexive/transitive closure conditions. Orchard reductions delete actual arcs and suppress actual vertices; isolated suppressed vertices are excluded from the active graph. The reordering relation allows invalid target graphs, which enlarges the source operation; excluding even that larger relation suffices.

## Verification performed

Run from this directory:

```sh
python3 checks/verify.py
python3 checks/verify_source.py
```

Both checks passed. The first independently checks graph degrees, root reachability, acyclicity and visibility; all 15 edge-deletion bridge tests; all four switchings by both reachability and literal pruning/suppression; all 1,080 entries in the six Lean reachability matrices and every positive path witness; the RF matrix; absence of an eligible ordering path; and all six orchard reductions and seven intermediate states.

The second verifies that the Challenge's two definition blocks are exact copies of the canonical definitions; all 21 target signatures match the Solution and configuration; the Challenge imports only Mathlib and stays within the current size limit; every Lean file has a module header; proof modules and Solution contain no admissions, custom axioms, `native_decide` or unsafe declarations; and dependency pins are exact. These are source and finite certificate checks, not Lean elaboration.

**Not run:** Lean elaboration, kernel replay, the axiom audit, Comparator, NanoDa, or independent human review. The files for those subsequent checks are provided. From `lean/`, a reviewer with the pinned toolchain can run:

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake comparator --config=palomar/VisibleObstruction/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`; the manifest records Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Comparator command requires the registry's supported Comparator environment, including its sandbox dependency. No successful execution or registry acceptance is claimed.

## Literature and prior repository work

The [research log](docs/research-log.md) records the primary sources, search phrases, abandoned approach and exact remaining questions. The [selection audit](docs/selection-audit.md) covers repository paths, history, all fetched branch trees, and pull requests through #286. No previous attempt at `markin2019.1` was located. Earlier candidates were excluded after finding existing PRs, including `li2014.3` in #51/#52 and the cophylogeny candidates in #171/#236.

The source's planted-root convention, positive integer weighted objective, Definition 1 (cluster separation), Definition 12 (reticulation reordering), and distinct Theorems 2, 11, 13 and Corollary 14 were checked directly. The result does not contradict the source theorem, whose hypothesis is tree-child. Orchard conventions follow [Cardona, Ribas and Pons](https://doi.org/10.1007/s11538-023-01239-z), Sections 2–3. No published answer to the precise structural extension was found in the recorded search; this bounded audit does not establish publication priority.

## Layout and submission package

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`.

| Path | Contents |
| --- | --- |
| `docs/` | Paper PDF and LaTeX source, vector witness figure, selection audit and research log |
| `lean/VisibleObstruction/` | Canonical definitions, finite certificates, graph proofs, capacity bounds, orchard proof and exact objective |
| `lean/palomar/VisibleObstruction/` | Standalone Challenge, Solution, Comparator configuration and `formalization.yaml` |
| `lean/scripts/` | Copied-definition synchronizer and unexecuted axiom audit |
| `checks/` | Literal witness data, independent graph verifier and source consistency checks |
| `submission/` | Reproducible source package and checksums prepared for external replay |

The Challenge imports only Mathlib and copies the canonical definitions verbatim. Its 21 statements have matching proofs in the Solution. Palomar metadata describes this as a Partial research result with uncompiled proof drafts. A standalone snapshot of this question's contents is used for submission preparation because unrelated Lean files elsewhere in the monorepo do not all use the module system; the snapshot's project path is `lean`. Publication details and the exact snapshot revision accompany the submission package. Preparing the package does not submit it to Palomar.

## Credits and license

Prepared for repository maintainer The-Anh Vu-Le with OpenAI Codex (GPT-6 Astra Pro). Agents performed the repository and literature screening, mathematical research, proof drafting, independent graph checks, source review and packaging. No human proof review or endorsement by the cited source authors is claimed. The metadata records the automation and verification limits. Apache-2.0, under the repository's `LICENSE`.
