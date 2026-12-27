# Proof map

[Paper](paper.pdf) · [TeX](paper.tex) · [Targets](../lean/scripts/targets.json) · [Dependencies](paper_routes.tsv) · [Verification](../VERIFICATION.md)

[Main](../lean/BlockParsimony/Main.lean) states the results in `BlockParsimony`. The [Challenge](../lean/palomar/BlockParsimony/Challenge.lean) imports the definitions through [Options](../lean/BlockParsimony/Options.lean). The [Solution](../lean/palomar/BlockParsimony/Solution.lean) gives the proofs at the same types in `BlockParsimonyChallenge`. [Check](../lean/scripts/Check.lean) applies the threshold and approximation targets to explicit sums over the graph.

## Structural input

- [Defs](../lean/BlockParsimony/Defs.lean) gives a parent map with an external marker. `Net.Ordered` requires a list without repetition or the marker, with both parent slots later in the list or equal to the marker. Ordinary parents occupy both slots. `arc` charges zero to the marker. `energy` sums selected charges by head. `bill` adds unary tables including the one at the marker. A `Switch` is a function from vertices to Booleans shared across the entire word.
- [Bands](../lean/BlockParsimony/Bands.lean) defines `Split` by a partition of this list with a nonreticulate entry in each part, internal parents at every nonentry and at most \(k\) distinct-parent vertices per part. `Normal` bounds the outdegree by two. At free vertices the outdegree plus reticulation indicator is at least two and the part has at least two child parts. [Travel](../lean/BlockParsimony/Travel.lean) adds the undirected degree bound three and internal minimum degree two for nonsingleton parts in `Binary`.
- The paper constructs this data by deleting bridges and bypassing parts with one exit. A root may have the marker as parent. The graph hypotheses suffice for the proof even without a unique root. The vertices fixed by `fixed` are all observed taxa in the application. In `BlockOpt` a solution is overwritten there with the prescribed words, which ensures feasibility. The exact program permits arbitrary allowed-word predicates, including coupled masks. Site compression and batching use site or batch separability.
- Natural minima use `mn`. Even for an infinite nonempty alphabet the nonempty ranges in the minimizations have least elements. The cost analysis takes a finite explicit alphabet and a finite graph. The definitions of minimization and strict descent are noncomputable. The proof compares the cost of the resulting descent to the independently defined optimum.

## Word optimization and certificates

| Paper | Lean result |
| --- | --- |
| `lem:independent` | `independent_blocks` and `split_lower` in [Main](../lean/BlockParsimony/Main.lean) use the finite sums in [Columns](../lean/BlockParsimony/Columns.lean). Block costs are functions of switches after minimization of each extension. |
| `lem:survey` | `survey_exists` uses [Height](../lean/BlockParsimony/Height.lean) to construct relative shortest distances within each part and propagate entry offsets. The predecessor is internal away from entries. |
| `lem:fibres` | `word_transform` uses [Fibres](../lean/BlockParsimony/Fibres.lean) to prove upper and attained lower bounds for the scan on any enumeration of the coordinates without repetitions. |
| `lem:step` | `vertex_elimination` in [Peel](../lean/BlockParsimony/Peel.lean) minimizes over the removed state and preserves the fixed-switch bill. |
| `lem:piece` | `switch_count` counts functions on the reticulation subtype. `piece_evaluation` in [Collapse](../lean/BlockParsimony/Collapse.lean) proves equality of optima after minimization of the surviving port table. |
| `thm:block` | `word_program` iterates collapse. `block_threshold` in [Goals](../lean/BlockParsimony/Goals.lean) uses a penalty of \(K+1\) and relates the value directly to feasible assignments. |
| `thm:layout` | `blob_schedule` uses [Schedule](../lean/BlockParsimony/Schedule.lean) to construct a legal ordering of all vertices with a bounded number of bits per piece and the same optimum. |
| `thm:merge` | `compressed_block` in [Columns](../lean/BlockParsimony/Columns.lean) joins independent site minimizers under fixed switches, permutes states bijectively and packs costs by multiplicity. Explicit integer weights amount to repeated copies. |
| `lem:ratio` | `arbitrary_display` uses [Regions](../lean/BlockParsimony/Regions.lean) and [Charge](../lean/BlockParsimony/Charge.lean) to bound the energy after switching with the same words. This preserves every allowed set. |
| `lem:vote` | `merge_choices` in [Conflict](../lean/BlockParsimony/Conflict.lean) compares the merged switch to every alternative at fixed batch words. |
| `thm:regret` | `conflict_certificate` proves the voting identity and `conflict_gap` compares both bounds to every feasible common solution given optimal batch witnesses. Reoptimizing the merged switch cannot raise its price. |
| `lem:branch` | `branch_minimum` in [Branch](../lean/BlockParsimony/Branch.lean) splits the full bill at a vertex. `conflict_branch` identifies a positive term whose forced choices each preserve legality and decrease the reticulation count by one. |

## Approximation

| Paper | Lean result |
| --- | --- |
| `lem:bypass` | [Structure](../lean/BlockParsimony/Structure.lean) defines `SingleExit`. [Passage](../lean/BlockParsimony/Passage.lean) gives the shortening and stretching calculations behind `bypass_witness` and `bypass_optimum`. `fixed_optimum` states the decision meaning of `BlockOpt`. |
| `lem:touched` | `active_parts` in [Charge](../lean/BlockParsimony/Charge.lean) bounds the active parts by counting their child entries and the internal and bridge charges at one site. |
| `lem:loss` | `disagreement` in [Difference](../lean/BlockParsimony/Difference.lean) combines the parent incidence sum, the active-part bound and coordinate expansion. |
| `lem:average` | `mean_charge` in [Shift](../lean/BlockParsimony/Shift.lean) sums the selected-edge triangle inequality over shifts for any plan with at most two pins per vertex across all shifts. |
| `lem:forest` | `forest_minimum` in [Forest](../lean/BlockParsimony/Forest.lean) cuts external arcs into unary charges and uses an explicit penalty to enforce held symbols at one site. |
| `lem:island` | `island_minimum` in [Assemble](../lean/BlockParsimony/Assemble.lean) constructs a single switch and attaining whole words for the local sum of site costs. The local competitors are bounded below by `zone_lower`. |
| `lem:assemble` | `simultaneous_repair` and `optimal_repair` use [Zones](../lean/BlockParsimony/Zones.lean) and [Assemble](../lean/BlockParsimony/Assemble.lean). Every cross-zone parent is held, so copying bits and words by head preserves optimality in every zone. |
| `lem:terminal` | `finite_search` in [Descent](../lean/BlockParsimony/Descent.lean) proves stability and nonincrease after descent with the initial energy as the step bound. |
| `thm:stable` | `approximation` in [Descent](../lean/BlockParsimony/Descent.lean) proves \(aE\le(a+1)\mathrm{OPT}\) for any sealed sparse plan with at least \(6(4k+1)(2a+1)\) shifts. |
| `lem:slices` | `depth_slice` in [Breadth](../lean/BlockParsimony/Breadth.lean) uses the prefix of the undirected distance layers and the internal degree excess. |
| `thm:cover` | `strip_cover` in [Stripes](../lean/BlockParsimony/Stripes.lean) and [Windows](../lean/BlockParsimony/Windows.lean) gives a plan with the pin and separation bounds and the zone size \(2(k+1)(2^h-1)\). A band is identified by its set of vertices. Only occupied zones require evaluation. |
| `thm:scheme` | `block_scheme` in [Goals](../lean/BlockParsimony/Goals.lean) selects a bounded plan independently of input words or weights, then proves agreement, nonincrease and the ratio for every initial assignment. Take \(a\ge1\) for a multiplicative approximation. |
| `thm:rounds` | [Rounds](../lean/BlockParsimony/Rounds.lean) proves `best_shift` by minimizing over simultaneous repairs. The `weighted_rounds` theorem allows any trajectory preserving observations that matches or improves on every shift optimum at each step. A geometric bound drives the nonnegative integral excess to zero. |
| `thm:menu` | `transfer_savings` in [Gain](../lean/BlockParsimony/Gain.lean) compares a greedy trajectory on nonnegative block gains with any matching of size at most the number of steps. The hypotheses give availability before the first intersecting pair, a marginal maximum at each step, intermediate credits bounded by the final ones and a telescoping total. |
| `lem:budget` | `budget_loss` bounds the energy difference for fixed words by the number of reticulations times the total weight. |

The transfer application identifies original branches with resources and scores singleton gains by tree parsimony. The proof of the clock conditions and the interpretation of inactive subdivisions are in the manuscript.

The paper explains why the graph hypotheses hold for the usual binary networks and how the results compose across successive bypasses and independent blocks. Its running times, finite representation of symbols and the Python implementations are outside the Lean statements. The [checks](../checks/verify.py) compare the algorithms with explicit switching and state enumeration.
