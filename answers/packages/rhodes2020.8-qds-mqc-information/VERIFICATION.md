# Verification

The exact graph checker constructs trees by leaf insertion. It classifies the constant-summary five-taxon fiber, evaluates every six-taxon topology on both witnesses and checks the scores of each optimizer on the opposite input. The results appear in [the graph certificate](checks/verification.json).

The [proof map](docs/proof-map.md) links the manuscript to Lean. The Challenge imports Mathlib and copies the library definitions. Its statements match the Solution. The pinned Lake build and the library and Solution axiom audit pass. The audit permits only `propext`, `Classical.choice` and `Quot.sound`.

The graph interpretation of the tree codes and the construction that glues sparse restrictions are manuscript arguments. Local Comparator accepted the Solution against the Challenge with Lean, NanoDa and verified Con-Ron. The replay uses independent module exports and selects NanoDa and verified Con-Ron as external kernels. The comparison preserves the theorem list, allowed axioms and input modules from the package configuration.
