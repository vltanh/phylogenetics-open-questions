# Proof map and verification

The [manuscript](paper.pdf) numbers the results in the order below. [Challenge](../lean/palomar/DisplayedAssignment/Challenge.lean) imports definitions only. [Solution](../lean/palomar/DisplayedAssignment/Solution.lean) supplies proofs from the library. The target namespace is `DisplayedAssignmentChallenge`. The [alignment](../lean/palomar/DisplayedAssignment/formalization.yaml) names each target in [Comparator order](../lean/palomar/DisplayedAssignment/comparator.json).

| Paper | Proof module | Lean declarations |
| --- | --- | --- |
| Theorem 1 | [Markers](../lean/DisplayedAssignment/Markers.lean) | `single_switch` |
| Theorem 2 | [Markers](../lean/DisplayedAssignment/Markers.lean) | `optimum_exists`, `all_optima_are_products`, `forcing_one_choice`, `marker_sum` |
| Theorem 2 | [Global](../lean/DisplayedAssignment/Global.lean) | `local_regret` |
| Theorem 3 | [Global](../lean/DisplayedAssignment/Global.lean) | `global_exists`, `global_iff` |
| Lemma 4 | [Law](../lean/DisplayedAssignment/Law.lean) | `ordered_mass`, `alignment_total`, `varying_reports` |
| Lemma 4 | [Risk](../lean/DisplayedAssignment/Risk.lean) | `columns_total` |
| Theorem 5 | [Grid](../lean/DisplayedAssignment/Grid.lean) | `positive_grid`, `alignment_bound`, `alignment_grid`, `profile_gap` |
| Theorem 6 | [Risk](../lean/DisplayedAssignment/Risk.lean) | `fit_size`, `fit_power`, `best_kept` |
| Theorem 6 | [Law](../lean/DisplayedAssignment/Law.lean) | `simultaneous` |
| Theorem 7 | [Risk](../lean/DisplayedAssignment/Risk.lean) | `affinity_columns`, `affinity_strict` |
| Theorem 7 | [Consistency](../lean/DisplayedAssignment/Consistency.lean) | `recovery_bound`, `recovery_limit` |
| Theorem 8 | [Markers](../lean/DisplayedAssignment/Markers.lean) | `intersection_union_size` |
| Theorem 8 | [Triplet](../lean/DisplayedAssignment/Triplet.lean) | `gains`, `fair_control`, `triple_size` |
| Proposition 9 | [Risk](../lean/DisplayedAssignment/Risk.lean) | `decision_floor` |
| Theorem 10 | [Robust](../lean/DisplayedAssignment/Robust.lean) | `score_edits`, `robust_guides` |

## Hypotheses and interpretation

- **Local topology.** The graph argument in Theorem 1 establishes the witness equivalence `hw` for every marker in a binary orientation. Lean takes that equivalence and proves the constant or single-switch profile. Theorem 2 sums arbitrary real marker losses, characterizes all ties, and bounds loss under uniform perturbation. The graph decomposition, location of the center and binary-lifting costs are manuscript arguments.
- **Whole-locus assignment.** Theorem 3 takes finite nonempty orientation and hypothesis families and additive real fits. In the implementation a hypothesis is a switching and its fit is the log of a positive profiled likelihood. Comparisons use exact products. The paragraph on orientation enumeration explains how the graph supplies the families. Lemma 4 proves normalization from ordered conditional rows and a deterministic site report. Nonnegativity gives the probability interpretation. `alignment_total` uses a common report and `varying_reports` permits a different fixed mask at each site.
- **Profile certificate.** Theorem 5 applies to the product of sums over allowed hidden-state assignments. The grid includes the root row, and a transition row used in several places is rounded once. The row construction is independent of the data. Lean proves existence of a dominating grid row, the multiplicative likelihood inequality and the log inequality. Compactness of the unrestricted model, the comparisons of maxima and the cost of evaluating a tree by pruning are explained in the paper. The certificate bounds the best continuous value. It does not determine every exact continuous tie.
- **Confidence.** Theorem 6 works with normalized full-data masses and a fixed representative satisfying the pointwise lower bound. The proxy can be exact or come from a grid. The fit threshold counts every parameter assignment, including those below the maximum. `simultaneous` combines marginal error bounds on a joint sample space. Under the common-orientation model, losing the true joint assignment implies losing a representative at some locus. This implication and the parent-deletion interpretation are in the manuscript. Theorem 7 uses identically distributed independent sites and a fixed family. The paragraph on a growing grid combines the finite inequalities with a compactness argument. Its varying-family limit is a manuscript consequence.
- **Gene triplets.** Theorem 8 takes the conditional coalescent category probabilities as input. Lean proves the gain identity, the conservative component test for a nonpositive contrast, its size under the trinomial mass formula, and the intersection bound for arbitrary events. The derivation of that sampling law and the large-sample power argument appear in the paper. Proposition 9 proves the minimum weighted classification error. The triangle example and observational-equivalence argument concern the specified models.
- **Errors in gene triplets.** Theorem 10 bounds the change in a contrast sum when at most `t` scores are replaced. Under independence across loci for each underlying contrast and a common mean per contrast, `robust_guides` bounds the probabilities of false support and missed support. Errors may depend on the true calls. The p-value inversion and rational rounding argument are in the paper.

## Replay

From the package directory run

```sh
python3 -B checks/verify.py
python3 -B checks/sync_palomar.py --check
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

The synchronization check derives the wrapper signatures and target list from the proof modules. The audit imports the full library and Solution, traverses each project module's declarations with `collectAxioms`, checks target presence, and admits only `propext`, `Classical.choice`, and `Quot.sound`. The statement placeholders in Challenge are separate from this audit. Comparator compares the independent statement and solution environments.

[Local checks](../checks/verify.py) use an ancestor-chain oracle for marker topologies, compare the compact optimum and forcing costs with exhaustive switching on synthetic nested cycles, test an invisible triangle, and sum exact trinomial masses. [Whole-alignment checks](../checks/global_checks.py) enumerate hidden-state assignments independently of pruning, including missing tips. They check the grid and the orientation example's pattern weights, likelihood ratios, ties, conflicting loci and parent restrictions. The checks sum an exact rejection probability over the finite observation space and enumerate triplet counts under adversarial replacements. These finite experiments exercise the implementation. Lean makes no claim about the Python interpreter or a network file parser.
