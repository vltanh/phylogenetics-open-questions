# Verification and statement correspondence

**Status: agent-reviewed draft, uncompiled.** There are complete proof scripts and no admitted proofs in the development or Solution. Challenge has 35 intentional theorem placeholders. No Lean build, kernel axiom audit, Comparator run, Palomar acceptance, or human line-by-line review is claimed.

## Paper-to-Lean map

All proof declarations below use namespace `MarkovGeoPIP`. The independent Challenge and Solution use `MarkovGeoPIPChallenge`. The source generator copies every definition and replays the complete proof development in Solution, because its independently declared `Model` type is not definitionally equal to a differently named structure.

| Numbered paper claim | Main declarations and coverage |
|---|---|
| Lemma 1: actual histories | `iterate_word_sum`, `wordList_injective`, `wordList_surjective`, `traceBlocks_sum`, `traceBlocks_injective`, `raw_history_has_trace`, `rawWeight_trace`, `invalid_trace_weight_zero`. Recursive finite words enumerate position/category paths; decoding produces actual nonempty category/length lists. Existence, uniqueness, total length, weight, and zero weight for nonmonotone paths are proved. |
| Theorem 2: convergence and elimination | `Model.kernel_contracts`, `Model.history_series_summable`, `close_equation`, `fixed_point_unique`, `resolvent_identity`, `resolvent_apply`, with `iterate_abs_bound`, `iterate_summable`, and `Model.emptyKernel_contracts` as helpers. The inverse is derived from convergent actual path powers and a unique linear equation. It is not an assumed oracle. |
| Theorem 3: likelihood and count | `Model.suffix_is_history_sum`, `Model.suffix_recurrence`, `Model.recurrence_unique`, `Model.finite_matrix_recurrence`, `Model.final_position`, `Model.rho_one`, `countMoment_summable`, `Model.count_is_history_sum`, `Model.count_recurrence`, `Model.posterior_mean_path_formula`. The count series uses `r+1`, so empty observations still contain at least one block. |
| Lemma 4: max-product closure | `simple_path_dominates`, `max_closure_exact`, `max_closure_matrix_apply`. Repeated-state cycles are deleted under weights in `[0,1]`; the maximum is attained among paths with fewer transitions than states. Endpoint decomposition gives finite matrix-vector max application. |
| Theorem 5: joint MAP recurrence | `finiteMaximum_mul_nonneg`, `Model.map_recurrence`, `Model.map_recurrence_unique`, `Model.map_history_attained`, `Model.raw_history_le_map`, with Bellman uniqueness as a helper. The maximizing raw-history witness assumes positive MAP weight, as in the paper. Initial category selection is the final finite maximum of `alpha[a] * value[a]`. |
| Proposition 6: PIP obstruction | `bridge_one_identity`, `bridge_two_identity`, `empty_bridge_beats_all_emptyfree`, with `positive_history_of_total_two` and `noempty_history_bound`. The two-column empty-free classification is exhaustive, including category choices of zero probability. The bridge need not be the global optimizer. |

The 35 target signatures are generated from these actual declarations. The full Solution includes their auxiliary lemmas. Its copied definitions, target signatures, and proof bodies are checked for byte-for-byte synchronization with the development by `lean/scripts/package_sources.py --check`.

## Domains and assumptions

The formal kernel and block coefficients are real numbers. `Model` includes `0 < rho ≤ 1`, row-stochastic nonnegative category transitions, nonnegative block masses, zero backward-position masses, constant category-specific diagonal empty masses, and a block-prefix row sum at most one. That last condition follows from a normalized block law; it is not automatic for arbitrary scores. Categories may be reducible, deterministic, or have zero transition probabilities. Empty masses may differ, vanish, or equal one.

The initial category mixture is algebraically an arbitrary real vector in the formal formulas. Its probability interpretation uses a nonnegative vector summing to one. Posterior means are interpreted only when the observation likelihood is positive. The actual normalized path-sum ratio is stated, but no abstract probability-measure implementation is claimed.

The PIP block law is cited background supplied through the interface. For Proposition 6 its one-taxon formula is written explicitly; the proof inequalities hold for all real `p > 0`, while the normalized letter-distribution interpretation additionally takes `p ≤ 1`. Its category means are `(1/100, 2/100, 1/2)` and transitions are deterministic `0 → 1 → 2 → 2` in the code's zero-based indices.

The raw path model retains each empty block and its category. It does not collapse an arbitrary number of invisible category changes into a single transition by assumption. Such changes are eliminated only by the proved series or max closure.

## Checks actually run

```sh
python3 checks/verify.py
python3 src/markov_geopip.py src/example.json
python3 lean/scripts/package_sources.py --check
```

The independent checks recorded in [checks/results.json](checks/results.json) passed:

| Check | Cases | Comparison |
|---|---:|---|
| Full augmented systems | 54 | A separate linear solve over all position/category states verifies likelihood and weighted count; independent bounded-length Bellman iteration verifies joint MAP. Inverse matrices are multiplied back to the identity. |
| Raw history series | 108 layers | Complete weak-composition and category-word enumeration verifies monotonic partial sums and rigorous prior-tail error bounds for likelihood and first moments. |
| Raw MAP | 18 models | Complete raw-history enumeration through the finite cycle-erasure bound matches the reported optimizer weight. |
| Iid specialization | 15 | Positive-composition enumeration with the independently derived scalar closure matches identical-row category transitions. |
| Genuine PIP obstruction | 1 | Direct block formula verifies both analytic ratios and that the returned positive optimizer includes empty blocks. |

Every exact-table MAP witness is re-evaluated from its raw category and length list. The fixtures include zero-column observations, `rho = 1`, zero-likelihood observations, deterministic and dense transition matrices, and mixed empty masses including zero and one. The raw-series bounds use `Pr(Z > M) = q^M` and `E[Z 1_{Z>M}] = q^M(M + 1/rho)` under the normalized geometric prior.

The numerical PIP example reports likelihood about `0.0023683348060800553`, expected total blocks `4.487412267560361`, and joint MAP weight `0.0005748095407015187`. Floating-point errors are not bounded by the Lean development. Block log accumulation mitigates a specific table-construction underflow issue; the subsequent numerical evaluator still uses ordinary probabilities.

## What was reviewed, and what remains

The authoring agent inspected the pinned Mathlib source APIs without invoking Lean. The integration agent independently checked substochastic convergence, the concrete raw-history codec, matrix elimination, and the Python recurrence. A separate agent reviewed cycle erasure, max closure, endpoint decomposition, Bellman uniqueness, descending-position recursion, the positive-weight raw MAP witness, and the normalized PIP counterexample. That review found no mathematical blocker and suggested an explicit contraction inequality, which was added.

The following are outside the formalized claims: machine operation or memory counts; Floyd–Warshall or Gauss–Jordan executable refinement; Python floating-point behavior; PIP pruning; the full stochastic PIP process; alignment/tree inference; biological-data benchmarks. The paper states these boundaries. Its ordinary algorithm analysis uses classical all-pairs closure and the proved semantic recurrence.

`lean/scripts/Audit.lean` is supplied for a later actual axiom audit. Metadata omits `status.axioms` because those dependencies were not measured. Comparator's standard permitted-axiom list is a policy for a future check, not an observed audit result. Later build and Comparator commands appear in the README.
