# Multiset transport for parental parsimony

Integer state counts and per-arc transport tables give the parental parsimony optimum on a finite rooted acyclic digraph. The output tree uses selected root paths, with one observed occurrence per original leaf. Internal requirements pin states or multiplicities at original vertices. The cost of each transition is its nonnegative arc-specific cost.

A minimum-cost flow evaluates each child’s cost given the multiplicity vectors. This gives an exact dynamic program on a supplied decomposition of the moral graph at fixed width and alphabet size. Its runtime is polynomial in the number of required copies. Unweighted Hamming costs and membership pins admit a distinct-state solution. The manuscript gives counterexamples for a common tree metric and for edge-weighted Hamming. [Manuscript](docs/paper.pdf), [Primary sources](SOURCE_AUDIT.md)

Run `python3 -m pip install -r checks/requirements.txt` and `python3 -B checks/verify.py` for the executable comparisons. The MILP uses a floating-point objective normalized by its largest coefficient. The routine evaluates the recovered feasible tree with the original costs. The optimizer’s reported optimality depends on the numerical solver’s tolerances.

The Lean Solution checks acyclic path uniqueness, the resulting per-vertex witness cap, and the exact capacity condition for assigning distinct parent copies along an arc. Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The full transport equivalence, Hamming reduction and gap examples have manuscript proofs, with statement specifications in `MultisetPPS.OpenGoals`. The standalone source archive and its checksum are under `submission/`.
