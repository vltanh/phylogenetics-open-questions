# Palomar verification handoff

Prepared for verification/submission; **not submitted or accepted**. The mathematical proof and proof scripts have agent review. Lean compilation was omitted for this research round.

Question status is **Partial**; the manuscript's theorem results are **Claimed**, subject to the stated pending verification. Circular-runtime findings remain checkpoint only.

- Project path: `qs-net.1-sparse-septet-evaluation/lean`
- Challenge: `palomar/SparseSeptet/Challenge.lean`
- Solution: `palomar/SparseSeptet/Solution.lean`
- Comparator: `palomar/SparseSeptet/comparator.json`
- Metadata: `palomar/SparseSeptet/formalization.yaml`
- Targets: all **45 public theorems**, comprising 26 in `SparseSeptet.Main` and 19 in `SparseSeptet.Full`.
- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (`v4.37.0-rc1`).

Challenge imports only the pure definition module `SparseSeptet.FullDefs`, which imports `SparseSeptet.Defs`; neither imports result proofs. Solution and Audit import `SparseSeptet.Main`, which imports the full-stage proof module. Challenge and Solution share canonical definitions and have identical declaration headers. The sync script separately checks declaration count, uniqueness, order and public-library coverage across both proof modules; it handles both inline tactic proofs and direct term proofs.

Before external submission:

```sh
python lean/scripts/sync_targets.py --check
python checks/verify.py
python checks/verify_full.py
python checks/static_review.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SparseSeptet/comparator.json
```

Comparator requires its standard sandbox; do not bypass isolation. Only the standard axioms `propext`, `Classical.choice` and `Quot.sound` are permitted. A runtime axiom audit has not run. Intentional Challenge holes are separate from the supplied complete proof-script drafts.

The formal operation model counts candidate visits, local probes and full-stage certificate/probe envelopes. The decoder and polynomial positive-output bounds are formal targets. Connecting these counts to dictionary runtime and memory usage is paper-level accounting; the Python runtime and hash table are not formalized. The 1-sided/2-sided reconstruction outputs and the conditional circular runtime route are outside the target set.

`python checks/package.py` creates `submission.zip`, `manifest.json`, and `submission.sha256`. Archive/source checks do not establish kernel acceptance.

## Archive and local audit

The ready-to-upload file is `submission.zip`; it preserves every relative path above. `manifest.json` records SHA-256 for each included source and `submission.sha256` records the archive checksum. Run `python checks/static_review.py` for package consistency, then `python checks/package.py` to regenerate after an edit. The static checker needs Python 3.11+, PyYAML and jsonschema; exact arithmetic checks use the standard library.
