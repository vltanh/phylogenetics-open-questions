# Proof guide

[Paper](paper.pdf) · [TeX](paper.tex) · [Definitions](../lean/BlockCover/Defs.lean) · [Statements](../lean/BlockCover/Main.lean) · [Comparator](../lean/palomar/BlockCover/comparator.json)

The mathematics is about labelled leaves. A Lean network uses a finite arc set and a root, with natural numbers for vertices. An isolated root represents a singleton. A display is a binary tree with the same nonempty clusters on its leaf set as a switching restricted to those labels. Internal vertex names need not agree. `TreeDisplay` chooses an actual suppressed representative. `TreeDisplay.lean` and `TreesCommon.lean` transfer success and final labels through restriction and equality of hierarchies.

`MinimalReduction` means an effective complete sequence satisfying the pair and suffix conditions. `ReducedFor` allows skipped picks on the target. The first mode of `Optimal` asks for the same final label and the second restricts rows to tree-child sequences. Optimality includes attainment by a finite set of distinct rows and the cardinality lower bound against every other cover. `LevelOne` uses connectivity by nonbridge arcs. `Shape` describes the short blocks. Distinct vertex identifiers ensure disjoint attachments.

| Manuscript | Compared results in `BlockCoverChallenge` | Proof |
| :--- | :--- | :--- |
| `lem:factor` | `factor_at_ports`, `factor_on_every_tree` | `Factor`, `Division`, `Double` and `Triple` give the bridge projections and tests for occupied ports. `Commute`, `Extract`, `Sockets`, `Project`, `Core` and `Projection` reorder the actual filtered subsequences. Disjoint picks commute on an arbitrary binary tree up to equality of the surviving hierarchy. |
| `thm:orchard` | `exact_survival_short_blocks`, `incompatible_short_block_family`, `exact_orchard_short_blocks`, `exact_nested_survival`, `exact_nested_orchard`, `exact_packed_family` | `Costs` and `Requests` separate lower bounds by incompatible witnesses and by the remaining unrestricted child. `Couple`, `Table`, `TwoPlans`, `Sheets` and `ThreePlans` construct local rows. `TwoValues`, `ThreeValues` and `Values` prove the bounds and the shape induction. |
| `thm:packing` | `exact_thick_diamond` | `Faces` and `Classify` encode the two full quotient displays and the hybrid winner. `Regular`, `Reserve` and `Packing` bound incompatible requests by assigning regular cells or marked layers. `LayerValues` realizes a family meeting the bound. |
| `thm:paired` | `exact_paired_fork`, `exact_paired_triangle` | `Bits` checks the rectangle inequality in the kernel. `Dual` sums it across the cell and layer pairs. `Paired`, `Joint`, `Together` and `LayerValues` assemble the mixed, singleton and hybrid requirements in the two modes. |
| `thm:tcs` | `binary_level_one_finite_tcs`, `binary_level_one_tcs_obstruction`, `binary_level_one_equal_finite_optima` | `Levels`, `Good`, `Locks`, `Pinned`, `Missing` and `TreeChild` use bridge induction on raw networks. A nonroot hybrid prevents a label from surviving its attachment. The long shortcut and long nonempty arm give different obstructions. In finite cases the transformation preserves all hits of a row. |

`Admissible` bounds the diamond product by the sum of the arm weights except at an allowed top diamond. It implies the corresponding nested hypotheses. `Packed` admits every diamond with a unit child. `Nested false` is the survival domain and `Nested true` permits the ordinary root exception. `Thick a m` specifies a diamond with packed children, all weights above one, arm product `a` and hybrid weight `m`. The paired theorems give separate values and do not invoke the nested product at that root.

The formal conclusions are finite mathematical statements. Bit complexity, the implementation of bridge parsing, Python indexing and the executable test harness are outside Lean. The recursive tables and construction of optimal covers have Lean proofs. The unrestricted orchard optimization problem remains open.

## Reproduction

Run the following from the package with Python 3.10 or later, PyYAML, and the pinned Lean toolchain with LeanExport, Comparator, Nanoda and Con-ron. Lake needs the dependencies in the manifest.

```sh
python3 checks/verify.py
python3 checks/sync_palomar.py --check
python3 lean/scripts/update_metadata.py --check
(cd lean && lake build)
python3 checks/comparator.py
python3 checks/check_routes.py
python3 checks/package_submission.py --check
```

The Challenge imports the definitions and declares targets with placeholders. The Solution imports the proof library and uses its theorems. The audit reads every library module and the Solution and permits only `propext`, `Classical.choice` and `Quot.sound`. It computes dependencies among named results through intermediate lemmas. The route check compares these with [the paper references](paper_routes.tsv). The archive contains the proof and reproduction sources without Lake build products or fetched dependencies.
