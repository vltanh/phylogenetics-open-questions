# Verification

AI review checked the chain graphs, the induced six-cycle obstruction, the transcript induction and the common-seed error bound. Lean verified the library and Solution using only standard axioms.

Entry queries reveal individual adjacency cells, with no degree, edge-count or ordering information. Randomized trees use finite seeds and per-input error bounds. The source question leaves the representation unspecified, so the catalogue answer remains partial.

The [formal verification record](checks/integration-verification.json) documents acceptance of the targets by NanoDa and the default Lean kernel. The independent Challenge contains intentional proof placeholders. The audit in `lean/scripts/Audit.lean` uses `import all` to inspect public and private declarations in the library and Solution. It rejects any dependence outside `propext`, `Classical.choice` and `Quot.sound`.

The finite checker enumerates vertex orders and minimum covers, checks single-entry changes and tests coupled query trees with rational seed weights. The general bounds use induction on the query tree and a weighted sum of the resulting inequalities. The [statement map](docs/PAPER_LEAN_MAP.md) identifies where the approximation proof uses output-size postprocessing.

The [verification commands](SUBMISSION.md) include comparison of source headers, metadata validation, manifest and member hashes, ZIP integrity and byte comparison with the package sources.
