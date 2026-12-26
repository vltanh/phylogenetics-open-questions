# Verification and proof map

The [paper](paper.pdf) and [TeX](paper.tex) use finite, nonempty alphabets, finite topology choices, and known attachments. A local cost excludes the attachment edge. An exposed cost includes that edge. For joint optimization, one legal topology must account for all sites of a compartment.

[Defs.lean](../lean/CompartmentProfiles/Defs.lean) defines the finite costs and rooted binary trees. [BlockDefs.lean](../lean/CompartmentProfiles/BlockDefs.lean) defines the binary words, sums of unary tables, and repeated exterior leaves. [ReferenceDefs.lean](../lean/CompartmentProfiles/ReferenceDefs.lean) specifies the observations and restricted group trees for the overlap example.

The theorem names below are in the namespace `CompartmentProfilesProof`. [Statements.lean](../lean/CompartmentProfiles/Statements.lean) lists the public statements in `CompartmentProfilesResult`. Comparator checks the corresponding names in `CompartmentProfiles`.

| TeX label | Lean targets | Meaning |
| --- | --- | --- |
| `eliminate` | `compartment_minima` | Joint minimization equals minimization after separate local choices for fixed exterior data. The type of local choices is shared across compartments. |
| `metric` | `metric_placeholder_iff`, `unit_root_set_exact` | The metric criterion includes uniqueness of the offset and of the allowed set. The unit identity works for integral costs. |
| `single` | `archetype_quartet_reversal` | For every assignment to the ambiguous columns the exact scores, including the internal offset, are $(6,5,6)$. Singleton scores are $(4,5,6)$. |
| `observe` | `envelope_triangle`, `exterior_one_leaf`, `exterior_observes_envelope` | The metric envelope obeys the one-sided distance bound. Repeated exterior sequences expose its value. The Lean statements use the same metric at every site and test multiplicities one and two. |
| `relax` | `coordinate_relaxation`, `local_choice_bound`, `local_choice_sharp`, `unit_coordinate` | The coordinate lower bound is attained by a common minimizer. A fixed local optimum loses at most one step per site and a repeated triple attains the bound. Each relaxed unit site has an exact terminal. |
| `boxes` | `unit_box_criterion`, `common_offset_terminal` | Exactness for nonempty root sets is equivalent to the offset, projection, deficit, and covering conditions. With equal costs it reduces to covering the projected product. |
| `two` | `smallest_binary_coupling` | Explicit profile values and impossibility of a real additive representation on the indicated rooted triple. Minimality follows in the text from the unique topology on at most two leaves and the single-coordinate case. |
| `many` | `external_profile`, `private_block_scores`, `explicit_profile_list_requires_every_topology`, `block_factorization` | Induction over a list of blocks yields the entire exterior score and its factorization. A designated word has a unique minimizing association. Every association must be retained by a topology list. |
| `obstruction` | `crossing_values`, `additive_diameter`, `additive_list_lower`, `approximate_list_lower`, `additive_list_upper` | The join and meet identity bounds the Hamming diameter assigned to each additive term. This gives both the small-error count and the weighted estimate at arbitrary error. The represented profiles attain the exact count. |
| `anchor` | `anchored_envelope`, `anchor_recovery`, `anchored_list_lower` | The repeated-leaf optimization maps each real unary table to another one without increasing the number of terms. The true envelope is unchanged. Applying the weighted estimate to the effective tables is the same substitution as for the small-error bound. |
| `uniform` | `single_profile_lower`, `single_profile_upper` | A discrepancy on constant and designated words forces error at least $k/3$. A slope of $2/3$ achieves the bound. |
| `overlap` | `overlapping_quartets` | The specified full alignment has scores $(6,8,8)$ and every overlapping restriction has scores $(4,3,4)$. |
| `fold` | `fitch_message`, `backbone_score` | The binary mask and offset give the full parent cost. Grafting the group trees and folding their summaries give identical total scores. |

The rooted syntax uses `leaf` and `fork` with binary observations. At a fork, `unitMessage` minimizes over the two root states, charging the incident edge to the parent. In `treeScore`, minimization over the parent removes that last charge. Rooting an ordinary quartet by subdividing an edge preserves its unit parsimony score. The exterior tree used in the lower bound is a common neighbor with two repeated leaves, which adds two changes at every mismatched site.

[Blocks.lean](../lean/CompartmentProfiles/Blocks.lean) fixes a binary backbone by folding the block list. An association designates which cherry lies outside the paired cherries within each block. Each private site is active in just one block. The other blocks contribute only their cherry counts. This representation suffices for an existence statement with a prescribed backbone. The interpretation as a set of clade constraints and the topology count from those constraints use the tree argument in the manuscript.

[FitchDefs.lean](../lean/CompartmentProfiles/FitchDefs.lean) represents the nonempty binary root set by its permitted states. [Fitch.lean](../lean/CompartmentProfiles/Fitch.lean) identifies the masked fold with the conditional cost recursion and proves exact reuse of group summaries on any finite collection of binary sites. The group trees may be estimated or supplied. Optimality is conditional on the chosen group trees.

## Reproduction

From the package directory run the commands below with Python 3.10 or later. They require only the standard library.

~~~sh
python3 -B checks/verify.py
python3 -B checks/experiment.py
python3 -B checks/backbone.py
~~~

[verify.py](../checks/verify.py) enumerates root cost vectors, quartet assignments, arbitrary small product boxes, binary triple costs, the private-block family, and tests of its factorization and crossing values. The checks compare the Fitch bit representation to scalar dynamic programming on the full set of binary columns for eight leaves. [experiment.py](../checks/experiment.py) regenerates the matched trial summaries and checks exact equality with [results.json](../checks/results.json).

The experiment packs site states in integer bits. It generates each branch mask of probability $2^{-d}$ by intersecting $d$ independent pseudorandom masks. Group size, seed schedule, generating split and rates are fixed by the script. The reference-set experiment uses strict consensus across tied optima, followed by full refinement if there is no common resolution. The score check and merge counts are deterministic. They do not measure elapsed time. The guide threshold calculation, consensus interpretation and simulation are outside Lean.

[backbone.py](../checks/backbone.py) reconstructs trees from aligned rows without a supplied grouping. It checks nontrivial split sets and the expanded scores of the selected trees against the cached search, then compares each deterministic trial to [backbone.json](../checks/backbone.json). The independent small-instance check in [verify.py](../checks/verify.py) uses exact average-linkage distances calculated from pairs of leaves. It evaluates every expanded backbone by scalar conditional costs and tests the split intersection and constrained refinement. The grouping algorithm, topology enumeration, consensus, simulations and recorded numerical comparisons are outside Lean.

From `lean/` run the following with the [pinned toolchain](../lean/lean-toolchain).

~~~sh
lake build
lake env lean scripts/Audit.lean
~~~

[Challenge.lean](../lean/palomar/CompartmentProfiles/Challenge.lean) imports only definitions and contains the statement placeholders. [Solution.lean](../lean/palomar/CompartmentProfiles/Solution.lean) imports the proofs. [Audit.lean](../lean/scripts/Audit.lean) checks all library and Solution declarations, including auxiliary ones, for axioms outside `propext`, `Quot.sound` and `Classical.choice`. It emits `.lake/route_deps.tsv` for the paper targets. [sync_targets.py](../lean/scripts/sync_targets.py) reads the statements and synchronizes the wrappers, Comparator target names and audit references. The local Comparator checks the targets using the default Lean kernel, NanoDa and verified con-ron.
