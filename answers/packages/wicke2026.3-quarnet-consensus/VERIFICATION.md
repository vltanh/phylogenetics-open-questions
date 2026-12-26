# Verification

Run these commands from the package directory using Python 3.10 or later. Leave Python assertions enabled.

```sh
python3 -B checks/verify.py
python3 -B checks/level_one.py checks/level_example.json --support
python3 -B checks/consensus.py checks/example.json
```

## Executable checks

[The test driver](checks/verify.py) writes [integer results](checks/verification-results.json). It compares restrictions of gall graphs with the port-word rule, weighted optima with direct permutation scoring, and amplified scores with the anchor and residual bounds. It tests whether integer division yields the optimum Kendall score.

[The level-1 tests](checks/check_level_one.py) enumerate candidates by partitions and orders for taxon sets of sizes four through six. For test profiles including conflicts and extra weighted rows, they compare the reported optimum with direct scoring of the enumerated view tables. They independently prune labelled graphs to check the view rule on all small tables through five taxa and a sample at six. For every tested profile the conditional minima for each quartet view are compared with exhaustive scoring. Extra votes at and above a threshold test ties and strict preference. The tests cover the bridge split criterion, anchor projection and rejection of malformed or unrootable graphs. The [worked profile](checks/level_example.json) has an optimal score of 10 with a unique view table. These finite tests exercise the implementations. The proof of correctness for arbitrary sizes is in the [paper](docs/paper.pdf).

## Lean

Use the pinned toolchain and Lake dependencies in [lean](lean/README.md).

```sh
cd lean
python3 -B scripts/package.py --check
python3 -B scripts/static_audit.py
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
python3 -B ../checks/comparator.py
```

The [Comparator replay](checks/comparator.py) uses fresh exports with Lean, NanoDa and verified Con-Ron from the local toolchain. The source checks verify the generated files, imports, immutable pins and separation of the statement templates from the proofs. The [source report](checks/source-audit.json) records hashes. The intentional statement holes belong to [Challenge](lean/palomar/GallConsensus/Challenge.lean). [Solution](lean/palomar/GallConsensus/Solution.lean) imports the proof library and supplies the corresponding terms. The [Comparator configuration](lean/palomar/GallConsensus/comparator.json) lists the targets and permitted axioms.

The [Lean audit](lean/scripts/Audit.lean) uses `collectAxioms` on declarations throughout the library and Solution. It requires every target, rejects dependencies beyond propositional extensionality, classical choice and quotient soundness, and exports theorem dependencies to `lean/.lake/route_deps.tsv` relative to the package. The [proof map](docs/FORMALIZATION.md) describes the graph interpretation and exact hypotheses of the formal results.
