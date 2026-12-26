# A sharp quartet ambiguity for level-two borrowing networks

In temporal binary networks of exact level two, with simple root suppression and unrooted girth at least six, quartet containment forces the same unrooted labelled graph at six leaves. At every size from seven onward there are distinct graphs with equal unions of rooted clades, genetic gain sets, splits and quartets. The seven-leaf pair requires six observed leaves to separate homoplasy-free supports. With fixed interior irreversible binary edge probabilities and positive history weights, a determinant of pairwise absence covariances has opposite signs on the two examples.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/warnow2023.4.json) · [Sources](docs/PRIOR_WORK.md) · [Credits](docs/CREDITS.md)

## Scope

The clade and quartet unions fail to identify level-two graphs in the bidirectional extension. The common single-gain law permits gain allocation conditional on the history. The fixed-parameter determinant separates this particular pair. Statistical identifiability for the full WERN 2023 process at level two remains open.

The vertices carrying leaves `a` through `g` have labels `0` through `6` in the Lean examples. The pattern `ab | cd | ef` separates them even with `g` missing. With at most two nonsingleton observed classes, inclusion of genetic clade unions transfers every compatible character to the other network.

## Reproduction

Run `python3 -B checks/verify.py` with Python 3.10 or later. The [checker](checks/verify.py) compares the clade unions, restrictions of convex partitions and rational probabilities. It checks the sign at a positive parameter point, validates the manuscript's colourings and tests containment across all six-leaf placements and labellings.

In `lean/` run `lake build` and `lake env lean scripts/Audit.lean`. The [Challenge](lean/palomar/LevelTwoWern/Challenge.lean) contains statement placeholders. The [Solution](lean/palomar/LevelTwoWern/Solution.lean) imports [Main](lean/LevelTwoWern/Main.lean) independently. The audit checks the library and Solution. The [Comparator configuration](lean/palomar/LevelTwoWern/comparator.json) specifies the targets. The [archive](submission.zip), its [checksum](submission.zip.sha256) and [manifest](MANIFEST.sha256) identify the package.

## Proof map

Lean verifies the graph witnesses, iterated grafts at leaf a, minimum size bound with an explicit parallel-edge counterexample, six-leaf recovery under quartet containment, partial observations with arbitrary hidden states, the conditional gain law and the sign of the absence determinant. SimpleSuppression excludes contacts joining the root children. UnrootedIso fixes the labels and forgets directions and contact marks. The probability formulas describe individual laws, with no inference claim for pooled heterogeneous characters.

[Defs](lean/LevelTwoWern/Defs.lean) gives the genetic and contact arcs, history choices and observation rules. [Scaffold](lean/LevelTwoWern/Scaffold.lean) defines simple suppression. [Frame](lean/LevelTwoWern/Frame.lean) records the six-leaf adjacency template. [SupportDefs](lean/LevelTwoWern/SupportDefs.lean) allows missing states. [FactorDefs](lean/LevelTwoWern/FactorDefs.lean) gives the history weights and path products.

| Theorem | Implementation | Manuscript |
| :--- | :--- | :--- |
| `graft_simple` | [Collision](lean/LevelTwoWern/Collision.lean) | Theorem 1, graph and clade witnesses |
| `seven_port_collision` | [Collision](lean/LevelTwoWern/Collision.lean) | Theorem 1, graph and clade witnesses |
| `grafted_collision` | [Collision](lean/LevelTwoWern/Collision.lean) | Theorem 1, graph and clade witnesses |
| `conditional_one_gain_collision` | [Collision](lean/LevelTwoWern/Collision.lean) | Theorem 5, joint single-gain law |
| `irreversible_separation` | [Factor](lean/LevelTwoWern/Factor.lean) | Theorem 6, irreversible binary changes |
| `level_two_needs_six` | [Lower](lean/LevelTwoWern/Lower.lean) | Lemma 2, girth bound |
| `six_leaf_shape` | [Main](lean/LevelTwoWern/Main.lean) | Lemma 2, equality case |
| `transfer_support` | [Main](lean/LevelTwoWern/Main.lean) | Theorem 4, genetic split transfer |
| `suppression_counterexample` | [Parallel](lean/LevelTwoWern/Parallel.lean) | Section 3, simplicity of root suppression |
| `six_observations` | [Patterns](lean/LevelTwoWern/Patterns.lean) | Theorem 4, paired observations |
| `three_states_separate` | [Patterns](lean/LevelTwoWern/Patterns.lean) | Theorem 4, paired observations |
| `paired_observations` | [Patterns](lean/LevelTwoWern/Patterns.lean) | Theorem 4, paired observations |
| `six_leaf_containment` | [Sharp](lean/LevelTwoWern/Sharp.lean) | Theorem 3, recovery on six leaves |
| `six_leaf_quartets_determine_unrooted_graph` | [Sharp](lean/LevelTwoWern/Sharp.lean) | Theorem 3, recovery on six leaves |
| `two_support` | [Support](lean/LevelTwoWern/Support.lean) | Theorem 4, lower bound for observed leaves |
| `small_support` | [Support](lean/LevelTwoWern/Support.lean) | Theorem 4, lower bound for observed leaves |
