# BoundaryTrees

The library formalizes the intersection rules for finite switching mixtures and the tree-valued criterion for level-one cycle layouts. The labels in Lean docstrings identify results in the accompanying paper.

Run these commands in the Lean project with the pinned toolchain and dependencies.

```sh
lake build
lake env lean scripts/Audit.lean
```

The build includes `BoundaryTrees.Challenge`, whose open proof slots define the benchmark. `BoundaryTrees.Solution` imports the proved library and gives matching theorem signatures in the `BoundaryTreesChallenge` namespace. The audit loads the proof bodies of all library modules and the Solution, checks the axioms transitively and writes `.lake/route_deps.tsv`.

The package includes the comparison driver `checks/comparator.py`. Run `python -B checks/comparator.py` from the package root with the pinned Lean installation and local Comparator tooling. The configuration is `palomar/BoundaryTrees/comparator.json` relative to this project.
