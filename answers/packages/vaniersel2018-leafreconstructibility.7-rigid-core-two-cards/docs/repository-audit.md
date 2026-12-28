# Reproducing the checks

[Source synchronization](../lean/scripts/sync_package.py) copies the shared definitions and theorem signatures into the Challenge and supplies the corresponding library proofs in the Solution. The [source checker](../lean/scripts/check_package.py) verifies the toolchain and dependency pins, checks these generated files and scans the proof modules. The [axiom audit](../lean/scripts/Audit.lean) prints dependencies for library and Solution declarations.

[Exact finite tests](../checks/verify.py) produce [the recorded results](../checks/results.json). The [archive builder](../checks/build_submission.py) selects manuscript, proof, metadata, diagnostic and note files and compares the deterministic archive and checksums in check mode.
