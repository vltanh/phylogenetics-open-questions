# Exact paper–Lean correspondence

Status: **Claimed; source-reviewed, uncompiled**. All main numbered statements have draft proof terms. No statement is claimed kernel-verified. The paper's tree notation maps to `RFEnvelopes.Tree` below.

## Definitions

| Paper | Concrete source definition |
|---|---|
| Rooted binary tree, distinct labels | `Tree`, `Tree.Good` (recursive disjoint leaf sets) |
| Same distinct taxa | `SameTaxa` |
| LCA depth | `rootDepth`, recursively descending the unique child containing the queried nonempty cluster |
| Strict intermediate count M | `edgeInterior`, `intermediates`; `edgeInterior_count` proves the natural path-count formula for ordered depths |
| D, O, T, E | `duplicates`, `oneDup`, `doubleDup`, `equalEdges` |
| L and C | `loss := M+O`, `crossings := L−D`, using cited source identities |
| Q and Sackin index | `depthSum`, `sackin` |
| Root spanning; caterpillar | `RootSpanning`, `Caterpillar` |
| Half RF | `halfRF := card(clusters G \ clusters S)` |
| Common-cluster certificate | `RFDecomposition`: concrete components, sum of `size−2`, score sums, positive size; no score inequalities |
| One maximal component | `SingleMaximal` with `MaximalComponent` |
| Explicit trees | `comb`, `markedComb`; `pad` adds common fresh root pendant leaves |

## Numbered results

| Paper result | Library declarations | Proof correspondence | Palomar target |
|---|---|---|---|
| Theorem 1: RF bounds and equality | `rf_upper_bounds`, `rf_upper_equality` (`Aggregation.lean`) | Component bounds plus exact quadratic sum and positive cross terms; certificate has one component iff aggregation is tight | `rf_bounds`, `rf_equality` |
| Theorem 2: attainment for all k,m | `upper_cluster_difference`, `upper_halfRF`, `upper_witness` (`Clusters.lean`); `padded_upper_witness` (`Padding.lean`) | Actual clusters are enumerated; upper component shape yields scores; actual pendant invariance is iterated | `sharpness` |
| Lemma 3: telescoping identity | `intermediate_energy`, `same_energy` (`Accounting.lean`) | Structural induction sums literal edge-depth terms and cancels internal/root contributions | `energy` |
| Lemma 4: Sackin/E bounds and equality | `sackin_bound`, `sackin_eq_iff` (`TreeFacts.lean`), `equalEdges_bound`, `equalEdges_exact` (`Accounting.lean`) | Binary split induction, nonnegative `(a−1)(b−1)`; leaf edges cannot have equal LCA images; all other edges are equal under root spanning | Supporting library results |
| Theorem 5: component bounds/equality and event counts | `component_M_bound`, `component_C_bound`, `component_L_bound` (`Accounting.lean`); their `_eq_iff` declarations and `component_max_counts` (`Accounting.lean`, `Equality.lean`) | Exact energy and two nonnegative deficits; top species root leaf forces overlapping root-spanning clades, so T=0 | `component_bounds`, `component_equality` |
| Lemma 6: common pendant split | `common_pendant_invariance` (`Padding.lean`) | Shifts every old depth by one; new edges have zero cost; common new clusters do not alter RF | `pendant` |

All Palomar targets use the namespace `RFEnvelopesChallenge`. The standalone Challenge contains a byte-identical copy of `Defs.lean`'s shared block and the exact statement types from `Solution.lean`. It imports Mathlib only. The sync/check script enforces that source equality.

## Deliberate boundaries

1. **General decomposition construction:** the paper cites Zheng–Zhang for the common-cluster RF/D/L framework and gives a local edge-path argument for original M-additivity. The formal theorem is explicitly conditional on `RFDecomposition`; it does not assert an unproved Lean constructor for arbitrary G,S. No axiom asserts that such a certificate exists. This boundary is visible in the theorem statement, metadata and abstract.
2. **Crossing/annotation encoding:** the source identities `L=M+O`, `C=L−D` are used as definitions. The literal annotation losses are independently checked in Python, but neither annotation nor the original crossing graph is separately formalized in Lean.
3. **Previously known background:** the discussion of `DC=L−2D`, lower bounds, published logarithmic equivalence, and older global/bijective diameters is not presented as new numbered formal results.
4. **Lean validation:** declaration bodies are source-reviewed draft proofs. No compilation, elaboration, Comparator, axiom extraction or kernel validation has been performed. A source audit is not a substitute for those steps.

The new RF inequalities do not appear as assumed fields. Concrete component bounds and explicit witness scores are derived from actual tree structure. The certificate boundary affects only the passage from the published full decomposition framework to arbitrary original input pairs.
