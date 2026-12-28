# Verification scope for exact QFM recovery

The [manuscript](paper.pdf) defines the initialization model and the role of multiplicities. The [shared definitions](../lean/QfmExact/Defs.lean) encode an unrooted binary topology by the ordered rooted tree below the neighbour of an anchor leaf. The distinctness proof prevents duplicate labels. Edge splits include both orientations, with a singleton on each pendant edge. Leaf labels are natural numbers, so finite labels can be renamed. Only masses on the current leaf set matter.

## Formal targets

[Solution](../lean/palomar/QfmExact/Solution.lean) supplies proofs for the independent [Challenge](../lean/palomar/QfmExact/Challenge.lean) in the namespace `QfmExactChallenge`. The following entries use declaration suffixes.

| Manuscript | Lean | Scope |
|---|---|---|
| Lemma 1 | `pass_screen_iff`, `checked_improvement` | Equivalence between the locked-set recursion and improvement on every complete pass, and the implication for one checked input. |
| Lemma 2 | `restriction_has_product_multiplicities`, `glue_restrictions` | On a true cut the contracted split family is an induced binary tree, all quartet multiplicities agree and lifting both restrictions restores the original splits. |
| Theorem 3 | `local_recovery`, `screened_recovery` | Sufficiency of same-total tests on smaller inputs, or all screens through a bound. |
| Theorem 3 | `necessary_screen`, `screen_characterizes_recovery` | Failure of a screen supplies a wrong run, giving equivalence for arbitrary feasible starts above four leaves. |
| Theorem 4 | `five_gain`, `five_recovery` | Immediate strict improvements on five leaves and recovery on three to five leaves with any positive integer masses. |
| Theorem 5 | `six_screen`, `six_bound`, `six_recovery` | All unit inputs on six leaves pass. The unconditional bound on total mass is six. |
| Example 6 | `caterpillar_pass_escapes` | From the specified nonedge every eligible first move loses, every completed pass reaches nine and only balanced edges attain that maximum. |
| Lemma 7 | `tree_supports`, `arbitrary_supports` | Products count total multiplicity per support even when resolutions disagree after arbitrary restrictions. |
| Theorem 8 | `last_cut_obstruction` | Every nonunit descendant with at least four leaves has a possible last dummy meeting every score ceiling. |
| Corollary 9 | `pruned_recovery` | Unit input recovers if all same-total inputs with at least six current leaves pass whenever they are unit or satisfy the last-cut test. |

The two orientations of a cut give the same score. `Pass` requires a maximal legal move sequence, with gain first and satisfied count second. `Refines` includes the no-gain stopping pass. `Runs` requires a complete recursion on both projected record lists and returns their lifted split systems. Duplicates after projection are retained and counted. The [converse proof](../lean/QfmExact/Converse.lean) shows that a wrong root cut can be completed to a run even if the child lists disagree on some resolutions. A seed satisfying an observed record always exists on four leaves in this case. The implication from failure to an incorrect run uses freedom of initialization. It need not apply to a particular sorted initializer.

The [kernel calculation](../lean/QfmExact/Six.lean) recursively splits a fixed list into ordered rooted forms. It verifies renaming witnesses for the six-leaf shapes and checks every nonedge start on the representatives with a Boolean recursion and direct record counts. [Relabel](../lean/QfmExact/Relabel.lean) transfers the result to all labels. [Finite](../lean/QfmExact/Finite.lean) uses positivity to show that six leaves of total mass at most six have only unit masses.

The [reachability proof](../lean/QfmExact/Reach.lean) uses `Descends`, which allows either child of an accepted cut, regardless of the initialization or whether the cut is true. The [record inequality](../lean/QfmExact/Moves.lean) and the [sum bound](../lean/QfmExact/Bounds.lean) compare the child score with possible lost support mass in the parent. This proves a necessary test. No converse reachability claim is used.

## Open formal verification goals

Theorem 10 uses external enumeration. In particular the following statements at total mass 17 remain open as Lean proof obligations. They are stated here without proof terms and excluded from the verified target list.

```lean
theorem every_weighted_pass_improves (tree : Tree) (mass : ℕ → ℕ)
    (positive : PositiveMass tree.taxa mass) (bound : TotalMass tree.taxa mass ≤ 17)
    (size : 5 ≤ tree.taxa.card) (start : Side) (moves : List ℕ)
    (nonedge : start ∉ tree.splits) (pass : Pass (Input.ofTree tree mass) start moves) :
    ∃ cut, IsPrefixCut start moves cut ∧
      (Input.ofTree tree mass).score start < (Input.ofTree tree mass).score cut

theorem bounded_qfm_recovers (tree : Tree) (mass : ℕ → ℕ) (binary : 3 ≤ tree.taxa.card)
    (positive : PositiveMass tree.taxa mass) (bound : TotalMass tree.taxa mass ≤ 17) :
    Runs (Input.ofTree tree mass) tree.splits ∧
      ∀ out, Runs (Input.ofTree tree mass) out → out = tree.splits
```

A kernel proof of `ScreenBound 17` would imply `every_weighted_pass_improves` by `checked_improvement`, and `bounded_qfm_recovers` by `screened_recovery`. Conversely, the former yields the screen by `pass_screen_iff` and the latter yields it by `screen_characterizes_recovery`. The corresponding unconditional formal results hold through total mass six. The external checks through total mass 18 include 17. The filtered check at 19 gives only the unit-root result there. Neither computation is a Lean premise discharged by the build.

The sorted initialization examples, the C++ shape and mass enumeration and the numerical claims about the weighted witness in Example 11 are outside Lean. The last-cut inequality used to exclude that witness is a Lean theorem. The unrestricted unweighted question and the distinct PAUP* modification remain outside these results.

## Checking the package

The pinned Lake build and [kernel audit](../lean/scripts/Audit.lean) check the library and Solution. The audit imports private declarations and checks `collectAxioms` against propositional extensionality, classical choice and quotient soundness. It requires every Solution target. The [synchronization check](../lean/scripts/sync.py) compares the generated Challenge, Solution, Comparator target list and audit imports to their source signatures.

The [integer checker](../checks/exact.cpp) memoizes locked sets within a fixed starting cut. The columns record current leaves, generated rooted shapes before anchor filtering, retained assignments, feasible nonedges up to reversal and starts without immediate gain. The checker exits unsuccessfully if a legal complete path at or below its initial score exists.

| Invocation after compilation | Coverage | Output |
|---|---|---|
| `qfm-check 5 17 --all-anchors` | Unrestricted anchor, all positive vectors through total 17 | [results17](../checks/results17.txt) |
| `qfm-check 5 18` | Maximum-mass anchor or a cherry leaf for unit masses, totals through 18 | [results18](../checks/results18.txt) |
| `qfm-check 6 19 --unit-root` | Exact total 19 after applying Corollary 9 | [results19unit](../checks/results19unit.txt) |

Run `python3 checks/verify.py --full` to compare every replay with its saved output. The [direct reference](../checks/reference.py) classifies the induced quartet on each cut independently of the transform and compares the counts of starts and local maxima at smaller sizes. The [obstruction check](../checks/obstruction.py) sorts weighted records, verifies every new assignment against its displayed mate, computes all eligible ranks at every move, and exhibits a violating pair for each proposed last dummy in the [trace](../checks/obstruction.txt).
