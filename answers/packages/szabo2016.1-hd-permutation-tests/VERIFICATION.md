# Verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The audit traces dependencies through the library and Solution and permits only `propext`, `Quot.sound` and `Classical.choice`.

The source generator checks definition copies, exported signatures and the registered target list. The metadata schema and mapping to the paper are checked by `checks/static_audit.py`. The source and executable checks record separate results in `checks/static-results.json` and `checks/verification-results.json`.

The executable checks compare grouped counts with literal permutations, test the finite rank formulas and examine the Hamiltonian path encoding. The reference implementation uses its own random number generator. Its tests do not verify the statistical assumptions of a biological model.
