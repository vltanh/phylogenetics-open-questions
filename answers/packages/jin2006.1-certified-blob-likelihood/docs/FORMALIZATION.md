# Correspondence between the paper and Lean

The [paper](paper.tex) and the [formalization manifest](../lean/palomar/BlobLikelihood/formalization.yaml) identify results by theorem label. The [Challenge](../lean/palomar/BlobLikelihood/Challenge.lean) imports definitions and the [Solution](../lean/palomar/BlobLikelihood/Solution.lean) applies the declarations below. The [reference check](../checks/check_routes.py) uses the direct dependencies of these proofs.

| Paper result | Proof source | Declaration |
| --- | --- | --- |
| `thm:criterion` | [Main](../lean/BlobLikelihood/Main.lean) | `envelope_bound` |
| `thm:criterion` | [Main](../lean/BlobLikelihood/Main.lean) | `envelope_exact_iff` |
| `cor:universal` | [Main](../lean/BlobLikelihood/Main.lean) | `universal_collapse_iff` |
| `lem:dominance` | [Main](../lean/BlobLikelihood/Main.lean) | `dominance_safe` |
| `lem:values` | [Main](../lean/BlobLikelihood/Main.lean) | `jc_gall_values` |
| `prop:local` | [Main](../lean/BlobLikelihood/Main.lean) | `jc_gall_gap` |
| `lem:stem` | [Main](../lean/BlobLikelihood/Main.lean) | `mean_stem` |
| `lem:stem` | [Main](../lean/BlobLikelihood/Main.lean) | `jc_stem_factor` |
| `thm:amplification` | [Main](../lean/BlobLikelihood/Main.lean) | `scaffold_amplification` |
| `thm:amplification` | [Main](../lean/BlobLikelihood/Main.lean) | `scaffold_ratio` |
| `cor:size` | [Main](../lean/BlobLikelihood/Main.lean) | `arbitrary_size` |
| `thm:table` | [Main](../lean/BlobLikelihood/Main.lean) | `frontier_exact` |
| `thm:table` | [Main](../lean/BlobLikelihood/Main.lean) | `frontier_nonempty` |
| `thm:table` | [Main](../lean/BlobLikelihood/Main.lean) | `frontier_best` |
| `lem:order` | [Greedy](../lean/BlobLikelihood/Greedy.lean) | `stem_formula` |
| `lem:order` | [Greedy](../lean/BlobLikelihood/Greedy.lean) | `stem_dual` |
| `lem:order` | [Greedy](../lean/BlobLikelihood/Greedy.lean) | `ordered_stem` |
| `lem:order` | [Greedy](../lean/BlobLikelihood/Greedy.lean) | `sharp_stem` |
| `lem:order` | [Greedy](../lean/BlobLikelihood/Greedy.lean) | `sharp_product` |
| `lem:order` | [Greedy](../lean/BlobLikelihood/Greedy.lean) | `eval_sharp` |
| `lem:order` | [Greedy](../lean/BlobLikelihood/Greedy.lean) | `local_preference` |
| `thm:transfer` | [Greedy](../lean/BlobLikelihood/Greedy.lean) | `transfer_context` |
| `thm:transfer` | [Greedy](../lean/BlobLikelihood/Greedy.lean) | `transfer_optimal` |
| `thm:prefix` | [Tables](../lean/BlobLikelihood/Tables.lean) | `prefix_iff` |
| `thm:prefix` | [Tables](../lean/BlobLikelihood/Tables.lean) | `test_representative` |
| `thm:prefix` | [Tables](../lean/BlobLikelihood/Tables.lean) | `representative_best` |
| `thm:combine` | [Tables](../lean/BlobLikelihood/Tables.lean) | `combine_representatives` |
| `thm:combine` | [Tables](../lean/BlobLikelihood/Tables.lean) | `jc_preserves_order` |

Lean verifies the finite gall, amplification, exact tables, all-transfer optimum, uniqueness, prefix criterion and composition. The paper explains the graph construction and arithmetic cost. Independent checks prune literal switched DAGs and enumerate ordered contexts and candidate tables.
