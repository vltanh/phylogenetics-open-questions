# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

The labelled-word checker enumerates deletion histories and sums the time factors as polynomials in $s=\exp(-t)$. It tests the initial values, normalization and forward equations by coefficient comparison. For each deletion mask on active lengths it extracts the gap runs, computes their isolated probabilities and checks the product after clearing the no-event denominator. The parameters include positive, negative and zero perturbations. A control with matching perturbation signs has the same total exit rates and fails the factorization.

The single-site checker compares direct generator actions, powers, explicit permutation histories and profile identities using rational arithmetic. The solver accepts a JSON generator with `n` and a list of `rates` entries of the form `[survivor_mask, site, "rational"]`. With no input it evaluates the three-site example.

## Reproduction

The Python source audit uses PyYAML, jsonschema and Poppler. The source archive contains the v0.4 schema and the pinned Lean project. Generate the arithmetic and source reports before rebuilding the archive.

```sh
python checks/solver.py
python checks/verify.py
python lean/scripts/sync_interfaces.py --check
python checks/audit_package.py
python checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/BalancedDeletion/comparator.json
```
