# Common upper bounds: sparse constraints and canonical joins

**Question:** `moulton2004.3`, Moulton–Steel (2004), *Peeling phylogenetic “oranges”*, Section 4.
**Status:** partial structural advance; draft Lean proofs have been audited at source level but **not compiled**.

## Results

1. An arbitrary family of semilabelled forests has a common upper bound exactly when its explicit component-edge and component-separation demands admit a compatible hierarchy. The proof constructs a connected witness from an arbitrary forest witness.
2. The same existence problem reduces to rank-zero forests with at most two nonsingleton blocks per partition. The translation is polynomial in the finite input size.
3. For any nonempty family sharing a component partition, a common upper bound exists exactly when the component split unions are compatible. Their union forest lies below **every** common upper bound, including ones merging components. This gives a canonical join and a polynomial algorithm for this unrestricted class.
4. Every family of rank-zero forests with at most one nonsingleton block per partition has a common star upper bound.

These are structural reductions and a complete common-partition subclass, not a solution of the original unrestricted pair characterization. The general pair criterion in the paper's final section is explicitly conjectural.

## Source audit

- [Moulton–Steel 2004](https://doi.org/10.1016/j.aam.2004.03.003), Proposition 4.3, **already** proves rank-zero upper-bound existence equivalent to character compatibility and identifies its NP-completeness. This package does not claim that as new.
- [Gill–Linusson–Moulton–Steel 2008](https://doi.org/10.1016/j.aam.2006.07.007), Corollary 3.2, **already** gives the Möbius function by rank parity. This part of the catalogue row is not still open.
- [Steel 1992](https://doi.org/10.1007/BF02618470) supplies the prior quartet-compatibility NP-completeness result. The two-doubleton rank-zero construction is an explicit consequence, not a new proof of the source hardness theorem.
- The split/tree representation is classical background (Moulton–Steel, Proposition 2.1). Our Lean forest coordinates implement the original O1/O2 relation. No theorem assumes common-upper existence or the desired equivalence as a structure field.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Definitions](lean/ForestUpper/Defs.lean), [general reduction](lean/ForestUpper/Main.lean), [rank-zero translation](lean/ForestUpper/RankZero.lean), and [common-partition join](lean/ForestUpper/FixedPartition.lean).
- [Independent Palomar Challenge](lean/palomar/ForestUpper/Challenge.lean), [Solution](lean/palomar/ForestUpper/Solution.lean), [configuration](lean/palomar/ForestUpper/comparator.json), and [metadata](lean/palomar/ForestUpper/formalization.yaml).
- [Exact reference solver](checks/solver.py), [verification](checks/verify.py), and [results](checks/results.json).

## Formal scope

| Result | Declaration |
|---|---|
| Restriction equals separation | `restricts_iff_separates` |
| Explicit forest completion | `completion_laminar` |
| Arbitrary-family demand criterion | `hasUpper_iff_compatible` |
| Reduction to rank-zero forests | `forest_upper_rankZero_reduction` |
| One nonsingleton block is always feasible | `one_nonsingleton_common_upper` |
| Common-partition compatibility criterion | `fixedPartition_iff` |
| Union is an upper bound | `below_unionForest` |
| Union lies below every upper bound | `unionForest_le_upper` |

The same-partition criterion uses nonempty clusters oriented away from a fixed taxon in each block. The library's general hierarchy representation allows redundant coordinates, so no antisymmetry or uniqueness of raw `Forest` records is asserted. The paper derives uniqueness in the original Tuffley poset using its published antisymmetry theorem.

No proof source or Solution contains `sorry`, `admit`, or added axioms. The independent Challenge intentionally has six holes. This is a complete **draft** formalization: no Lean compilation, kernel axiom audit, NanoDa run, or Palomar comparator pass is claimed. The graph representation and prior complexity theorems are cited background; code running-time analysis and the Python implementations are outside the Lean kernel.

## Reproduce

```sh
python3 checks/verify.py
python3 checks/solver.py --same-partition checks/example.json
python3 lean/scripts/sync_challenge_defs.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ForestUpper/comparator.json
cd ../docs
latexmk -pdf -interaction=nonstopmode paper.tex
```

The first three checks run without Lean. The later commands are supplied for subsequent kernel/comparator verification. Lean and Mathlib are pinned to **v4.37.0-rc1**, including the dependency manifest. The Palomar project path is `moulton2004.3-forest-upper-constraints/lean`; nothing has been submitted.

## Remaining gate: arbitrary pairs

The [candidate criterion](checks/frontier.py) requires an acyclic component-overlap graph, no input edge cutting two overlap blocks, and compatible restricted split unions on every overlap. [Exploratory evidence](checks/frontier-results.json) covers all forest pairs through five taxa and 20,000 sampled pairs on six taxa. It is **not a theorem** and is not included among Palomar targets.

The missing general step is a simultaneous local-refinement lemma preserving separation of overlap hulls, followed by a faithful tree-gluing proof. The complete common-partition result does not assume that step.

## Credits

The-Anh Vu-Le directed the work. OpenAI Codex wrote the research draft, Lean proof drafts, and computations. No independent human review is claimed. Apache-2.0; see the repository license.
