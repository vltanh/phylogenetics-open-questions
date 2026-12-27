# Lean verification for galled completion

Build with `lake build`, then run `lake env lean scripts/Audit.lean` and `python3 -B ../checks/comparator.py` in this directory. The [audit](scripts/Audit.lean) examines declarations throughout the library and Solution, allowing only the standard axioms. It also writes the dependencies of paper statements to `.lake/route_deps.tsv`.

[Challenge](palomar/LocalCompletions/Challenge.lean) supplies comparison statements with placeholders. [Solution](palomar/LocalCompletions/Solution.lean) imports the proof library. [Metadata](palomar/LocalCompletions/formalization.yaml), [Comparator settings](palomar/LocalCompletions/comparator.json) and the [proof map](../docs/FORMALIZATION.md) specify the scope.

Lean proves the directed graph reduction in both directions for fixed and free ancestors, the forced graph count, the projection bound, additive optimization, row and column compression, and the exact size and attainment of the assignment search. The published complete-data criterion and network constructor, source NP-completeness, polynomial resource bounds and Python implementation are external.
