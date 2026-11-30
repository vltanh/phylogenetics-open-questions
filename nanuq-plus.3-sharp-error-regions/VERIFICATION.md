# Verification record

## Status

This is a **mathematically reviewed, source-reviewed, uncompiled draft**. No Lean compilation or kernel run is represented as having occurred. Comparator, NanoDa, and the Lean axiom/dependency audit remain pending. A successful static signature comparison does not establish that a Lean proof elaborates.

## Paper-to-Lean correspondence

All names below are in `QuartetErrors`. The 16 Palomar targets restate these signatures byte-for-byte apart from whitespace and namespace. `Challenge.lean` imports only the shared definition module. `Solution.lean` imports the proof library and invokes the named result.

| Paper statement | Lean declarations | Scope |
| --- | --- | --- |
| Lemma 1 | `reachable_iff` | Arbitrary probability triples, every budget in `[0,1]`; reset channel constructed in proof. |
| Theorem 2 | `interval_feasible_iff` | Every `0 ≤ L ≤ U ≤ 1/2`, including budgets zero and one. |
| Corollary 3 | `tree_feasible_iff`, `cut_feasible_iff` | Specified major coordinate or equality line. |
| Theorem 4 | `any_tree_feasible_iff`, `any_cut_feasible_iff`, `tree_margin_sorted`, `cut_margin_sorted` | Union over three coordinate choices and ordered-coordinate formulas. |
| Theorem 5 | `tree_box_lower`, `tree_box_attainment`, `cut_box_lower`, `cut_box_attainment` | Lower bounds for every box point and explicit attaining points. Ordered hypotheses are explicit in the tree bound and both attainers, matching the paper. |
| Proposition 6 | `positive_survives`, `positive_tree_attainer` | Positive-coordinate obstruction and strict tree-parameter attainment. |
| Theorem 7 | `four_cycle_inverse` | Explicit positive parameters for the displayed published local law. |
| Corollary 8 | `tree_cycle_ambiguity` | Both explanations and exclusion of every smaller nonnegative cap. |

The tree/cut margins are defined as minima of all three fixed-coordinate scores, so they are defined for unsorted box points as well. Sorting the input is ordinary coordinate relabeling. The formal statements retain their explicit order hypotheses; there is no claim to a separately formalized general permutation-transport library.

The graph-valued multispecies coalescent process is not formalized. Its published local quartet formulas are written explicitly and used as definitions. No external mathematical theorem is introduced as a Lean axiom or passed as a hypothesis that assumes a conclusion of this paper.

## Mathematical review

The necessity of the survival inequalities follows from the nonnegative diagonal summand. Sufficiency constructs a residual probability vector and its complete stochastic reset matrix. The truncated-spoke result eliminates the true minor probability and supplies a witness even at both endpoint budgets. The sorted tree margin is the gap between the two smallest coordinates; the broader cut null uses the smaller adjacent gap.

For the box theorem, the lower and attaining inequalities were checked separately. A gap can shrink by at most twice the coordinate radius. When the tree gap exceeds that amount, the originally smallest component remains smallest throughout the box. Transferring mass between the selected adjacent coordinates attains the bound while preserving the simplex. The positive-tree witness and 4-cycle inverse were substituted into their actual defining formulas.

Boundary cases reviewed explicitly include uniform observations, tied components, zero observed coordinates, `ε=0`, `ε=1`, `η=0`, an uncertainty radius larger than half the gap, and degenerate interval endpoints `L=U`.

## Executed exact-rational checks

Run `python checks/verify.py`. The deterministic output is:

```text
{'interval': 7644, 'channels': 3681, 'boxes': 17290, 'cycles': 45, 'thresholds': 91}
```

- Interval decisions are compared with independent direct lower/upper elimination of the single true parameter.
- Every feasible example's full `3 × 3` channel is checked entrywise for nonnegativity, row sums, diagonal caps, and exact matrix multiplication.
- Box checks compare direct margins and replay both attaining witnesses.
- The inverse parameters are checked strictly inside `(0,1)` and substituted into all three 4-cycle coordinates.
- A separate coordinating-agent regression checked an independent nine-flow-variable linear program at and below the predicted fixed-topology threshold on 66 denominator-10 probability vectors and all three topologies: 396 comparisons agreed. This numerical regression supplements the rational checks; it is not a proof.

`python checks/static_package.py` checks the target-name inventory, exact statement signatures, import boundary, complete proof-source inventory, absence of forbidden proof tokens outside the Challenge, and deliberate Challenge placeholder count. It also validates metadata against the bundled public `formalization.yaml` v0.4 schema when `PyYAML` and `jsonschema` are installed.

## Future kernel checks

From `lean/`, with the pinned Lean and Mathlib dependencies installed:

```sh
lake build
lake env lean scripts/Audit.lean
```

Then run the Palomar Comparator on `palomar/QuartetErrors/comparator.json`; NanoDa is enabled in that configuration. The setting is an instruction for a future run, not a record that NanoDa has passed. If elaboration changes a statement, regenerate the Challenge/Solution and re-review the paper before submission.

## Final presentation and cross-review

The coordinating agent rendered the complete five-page manuscript and visually inspected every page. No overflowing text or unresolved references remain. A separate agent reviewed the channel, interval, margin and inverse proofs; guarded tactic sequencing was applied where a preceding tactic might already close the goal. Archive hashes and the content manifest are supplied separately.

## Independent package audit

`python checks/static_review.py` checks unique target inventories, library/Challenge/Solution statement equality, correct proof-wrapper references, the pure-definition import boundary, admission-free proof sources, dependency pins, metadata schema, local links, the manuscript PDF and included license. These source/package checks do not run Lean.
