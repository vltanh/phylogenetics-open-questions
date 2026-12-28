# Verification

Run the executable checks and Lean build from the package root.

```bash
python -B checks/verify.py
sha256sum -c palomar-source.sha256
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/MinimumClosure/comparator.json
```

The executable verifier computes full closure by literal saturation, compares it with the reachability formula, and checks binary-tree realizability using the source's strict and equality clauses. It enumerates loop-free directed graphs through four vertices, tests subset closure equivalence and checks minimum generators by exhaustive search. Separate fixtures exercise both sides of the Hamiltonian budget and a condensation with transitive shortcuts. [Recorded results](checks/results.json)

The Lean Solution proves the restricted symbolic closure and its reachability characterization, strongly connected component ranks, the Hamiltonian budget, confinement of paths within a component and the necessity of arcs on quotient covers. The Challenge and the Solution have matching declaration types. The transitive axiom audit permits `propext`, `Quot.sound` and `Classical.choice` for the Solution. [Comparator configuration](lean/palomar/MinimumClosure/comparator.json)

The manuscript proves the extension to the source's full pair universe, the construction of binary trees and the complexity classification. It uses the source's classical-closure identity and polynomial algorithms. The manuscript also states the full optimum decomposition and the exact algorithm's time bound.
