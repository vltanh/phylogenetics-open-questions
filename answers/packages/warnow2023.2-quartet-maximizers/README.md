# The maximum quartet support trees of a WERN network

Under the WERN 2023 quartet support guarantee for vertex-disjoint cycles of length at least six, consistency depends on the amalgamation rule. On an eleven-leaf network, the probability that the 2014 Quartet FM rule with score $s-v$ returns a tree extendible to the true unmarked network tends to zero for every legal choice of ties. A polynomial-time selector using only the distinct quartet set consistently recovers the unrooted genetic tree and paired contact locations. It attains maximum quartet support on the exact input.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/warnow2023.2.json)

## Scope

Warnow, Evans and Nakhleh leave the amalgamation rule open. The example disproves a general guarantee even when duplicate quartets in recursive calls are collapsed. The direct selector gives a consistent implementation. These claims concern unweighted QTC sets and contact addition preserving the inferred tree. The behavior of specific ASTRAL and Quartets MaxCut implementations and estimators using character frequencies is separate.

Each cycle of length \(\ell\) contributes \(\binom{\ell-1}{2}-1\) independent maximizers. Under uniform ties, the chance of admitting completion to the unmarked network on exact support is at most \((4/9)^k\) for \(k\) cycles.

## Reproduction

Run the following commands from this directory with the Python standard library.

`python3 -B checks/verify.py` enumerates binary trees and checks placements, gluing and a QFM trace.

`python3 -B checks/initialization.py` verifies an initialization event under independent uniform tie orders.

`python3 -B checks/obstruction.py` constructs the cycle graph and scores moves at each candidate cut obtained by edge deletion.

`python3 -B checks/selector.py` tests the panel selector on a tree, the QFM example and networks with a bridge between cycles.

The [archive](submission.zip), [checksum](submission.zip.sha256) and [manifest](MANIFEST.sha256) identify the package.

## Formal statements

In `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [Challenge](lean/palomar/WernQuartets/Challenge.lean) contains comparison statements with proof placeholders. The [Solution](lean/palomar/WernQuartets/Solution.lean) imports [Main](lean/WernQuartets/Main.lean) independently. The audit checks the library and Solution. The [Comparator configuration](lean/palomar/WernQuartets/comparator.json) specifies the targets.

Lean proves the profile classification, completion counts, uniform probabilities and the six-cycle sampling limit, recovery of genetic quartets and paired blocks, QFM pass and score certificates and the selector and QFM success limits given exact-input convergence. The negative limit uses the necessary terminal and split conditions. The manuscript derives those conditions from QFM, interprets the network and bit masks, explains initialization and reconstruction by subdivision, and gives operation bounds. The QTC convergence premise is Theorem 1 of Warnow, Evans and Nakhleh.

[Defs](lean/WernQuartets/Defs.lean) defines trees, profiles, placements and passes. [SelectorDefs](lean/WernQuartets/SelectorDefs.lean) and [ContactDefs](lean/WernQuartets/ContactDefs.lean) give the input tests. [ForcedDefs](lean/WernQuartets/ForcedDefs.lean) specifies the cycle masks, child weights and legal passes.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `local_maximizers` | [Classification](lean/WernQuartets/Classification.lean) | Theorem 2, gap placement bijection |
| `global_maximizers` | [Classification](lean/WernQuartets/Classification.lean) | Theorem 3, independent local choices |
| `six_cycle_obstruction` | [Classification](lean/WernQuartets/Classification.lean) | Theorem 4, central cherry |
| `six_cycle_uniform` | [Classification](lean/WernQuartets/Classification.lean) | Theorem 4, uniform choice |
| `genetic_uniform` | [Classification](lean/WernQuartets/Classification.lean) | Theorem 3, uniform genetic selection |
| `completion_count` | [Completion](lean/WernQuartets/Completion.lean) | Section 3, local deletion count |
| `direct_contacts` | [Contacts](lean/WernQuartets/Contacts.lean) | Theorem 5, paired bottom blocks |
| `joint_consistency` | [Contacts](lean/WernQuartets/Contacts.lean) | Theorem 5, joint limit |
| `failure_limit` | [Failure](lean/WernQuartets/Failure.lean) | Theorem 7, limiting probability of success |
| `input_distinct` | [Forced](lean/WernQuartets/Forced.lean) | Theorem 7, distinct input |
| `root_improvement` | [Forced](lean/WernQuartets/Forced.lean) | Theorem 7, forced root gains |
| `child_improvement` | [Forced](lean/WernQuartets/Forced.lean) | Theorem 7, forced child gains |
| `unmarked_obstruction` | [Forced](lean/WernQuartets/Forced.lean) | Theorem 7, obstruction to a common deletion |
| `input_sizes` | [ForcedChecks](lean/WernQuartets/ForcedChecks.lean) | Theorem 7, support size and child multiplicities |
| `support_description` | [Orders](lean/WernQuartets/Orders.lean) | Lemma 1, permitted local resolutions |
| `select_genetic` | [Orders](lean/WernQuartets/Orders.lean) | Theorem 5, opposite gaps |
| `interior_cut_excluded` | [Orders](lean/WernQuartets/Orders.lean) | Section 3, ordinary quartet obstruction |
| `interior_cherry_obstruction` | [Orders](lean/WernQuartets/Orders.lean) | Section 3, interior cherry |
| `completable_plan_count` | [Plans](lean/WernQuartets/Plans.lean) | Section 3, global completion count |
| `completion_ratio` | [Plans](lean/WernQuartets/Plans.lean) | Section 3, exact fraction and exponential bound |
| `qfm_pass_witness` | [Qfm](lean/WernQuartets/Qfm.lean) | Theorem 6, moves and rollback |
| `direct_recovery` | [Selector](lean/WernQuartets/Selector.lean) | Theorem 5, selecting quartets from panels |
| `direct_maximum` | [Selector](lean/WernQuartets/Selector.lean) | Theorem 5, optimality of the selected profile |
| `selection_consistency` | [Selector](lean/WernQuartets/Selector.lean) | Theorem 5, genetic profile limit |
| `qfm_stationary` | [Stationary](lean/WernQuartets/Stationary.lean) | Theorem 6, cut maxima |
| `qfm_seeds` | [Stationary](lean/WernQuartets/Stationary.lean) | Theorem 6, tied seed frequencies |
| `six_cycle_limit` | [Uniform](lean/WernQuartets/Uniform.lean) | Theorem 4, sampling bound and limit |
