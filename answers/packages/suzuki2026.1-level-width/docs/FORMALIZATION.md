# Proof map

Lean verifies no-cut witnesses, finite count recurrences, threshold preservation, rounding, forced routes, shared-edge block charges, lift bounds, the threshold equivalence from routing and separation certificates, and the cut trace. The manuscript constructs the network and certificates, interprets the automata and proves the complexity consequences.

| Manuscript | Library | Scope |
| --- | --- | --- |
| Lemma 1 | [Witness](../lean/LevelWidth/Witness.lean) | `common_block` combines pairwise witnesses into a connected no-cut set by testing binary colourings before and after deleting a vertex. Extension to maximal blocks and the block-cut tree criterion are in the paper. |
| Theorem 2 | [Certificates](../lean/LevelWidth/Certificates.lean) and [Profiles](../lean/LevelWidth/Profiles.lean) | `root_threshold` tests the bound on all no-cut sets by the sizes of pairwise reticulation witnesses. `cap_join` and `cap_choice` yield `cap_exact` on arbitrary reachable [count expressions](../lean/LevelWidth/ProfileDefs.lean). The automaton determines which expressions occur. |
| Theorem 3 | [Profiles](../lean/LevelWidth/Profiles.lean) | `rounded_join_bound`, `rounded_term`, `scale_bound` and `selected_bound` control multiplicative error at a join, over the height and at selection. The rounding map is bounded on nonnegative reals. Restricting the power buckets to positive values at least one suffices for integral counts, with identity on the open interval below one. Rounding a maximum of rounded values has no effect for this map. |
| Theorem 4 | [Profiles](../lean/LevelWidth/Profiles.lean) | `gadget_forces_route` derives the retained route from the incidences required by the degree conditions. The ladder, tree decomposition and global subdivision are graph arguments. |
| Theorem 5 | [PackingDefs](../lean/LevelWidth/PackingDefs.lean), [Certificates](../lean/LevelWidth/Certificates.lean) and [Threads](../lean/LevelWidth/Threads.lean) | `forced_stage` derives routes and distinct parents. `cycle_solid` uses a simple path and its closing edge. `route_load` combines the cycles through each bin edge and injects unit tokens into the reticulations. `lift_level` uses separating cuts to charge each no-cut set to a single bin. `packing_threshold` combines the implications for any family with `Routing` and `Lift` certificates. |
| Theorem 5 | [WidthDefs](../lean/LevelWidth/WidthDefs.lean) and [Width](../lean/LevelWidth/Width.lean) | `cutwidth_trace` verifies every prefix of the explicit degree sequence. The parameter `extra` is the bin count minus two and the list stores item sizes minus one. [Packing checks](../checks/packing.py) compare the sequence to the degrees of the generated networks. |

The routing hypothesis supplies an assignment and a retained path through each unit token closing at its bin edge. The lift hypothesis supplies a support whose reticulations are exactly the tokens and witnesses a separating vertex for tokens assigned to distinct bins. The rail tree, selectors and stages in the paper establish these inputs. The code for the graph generator and the conversion of a topological cut bound to the source width parameters lie outside the kernel proof.

## Checks

Run from the package root with the pinned Lean toolchain, the matching Mathlib cache and local Comparator, Lean export, NanoDa and con-ron tools.

```sh
python3 -B checks/sync_palomar.py --check
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
cd ..
python3 -B checks/comparator.py
```

The [audit](../lean/scripts/Audit.lean) imports every library module and Solution, checks private declarations as well as public ones, and permits only `propext`, `Classical.choice` and `Quot.sound`. The Challenge contains placeholders for the targets. [The manuscript dependency table](paper_routes.tsv) records the references compared with the declaration dependencies.
