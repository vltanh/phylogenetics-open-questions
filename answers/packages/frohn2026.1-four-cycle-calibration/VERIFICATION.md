# Verification

## Executable checks

Run from the package directory with Python 3.11 or newer, PyYAML and jsonschema.

```sh
set -e
python3 checks/verify.py
python3 checks/verify_dna.py
python3 checks/verify_collision.py
python3 checks/verify_parity.py
python3 checks/verify_full_collision.py
python3 checks/verify_global.py
python3 lean/scripts/sync_targets.py --check
python3 checks/static_review.py
```

The local scripts expand finite site laws, compare projected kernels and pair marginals, check the star factorization and permutation, and test calibrated inequalities. The scripts emit their results as JSON. The global test enumerates displayed trees and evaluates exact rational moments by summing over vertex states with a pruning recursion. Ordinary tree distances supply the expected profile.

A rational grid checks the polynomial inequality behind the log-ratio bound, including unequal arc fidelities. A parallel-edge example allows an identity kernel on one incoming edge. The JC example uses the parameters of Theorem 10. All separate binary pairing scores vanish, and the mixed test distinguishes the true bridge under every relabeling. The K3P example includes occupied triangles on both sides of a bridge. For linked cycles the tests compare the recovered cluster hierarchy, circular orders and hybrid locations to the generating graph under K2P and K3P. A run with all nonrepresentative tables set to zero exercises completion before the scan reaches those tables. The alignment and conflicting-label cases test the estimator interface. These are finite examples. They provide no Monte Carlo estimate of the failure probability.

## Lean and Comparator

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 ../checks/comparator.py
```

The last command requires a local Comparator installation. The pinned Lake build and local Comparator pass with Lean, NanoDa and verified Con-Ron. The audit imports all proof modules and the Solution with proof bodies visible. It applies `collectAxioms` to each declaration, including private and generated declarations. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The Challenge contains the target statements with intentional placeholders. The [proof map](docs/FORMALIZATION.md) documents the assumptions.

Rebuild the PDF with `cd docs && tectonic paper.tex`.
