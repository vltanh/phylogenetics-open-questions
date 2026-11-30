# Palomar verification handoff

This package is **prepared for verification/submission**, not submitted or accepted. Proof sources are complete reviewed drafts; compilation was intentionally omitted for this research round.

- Project path: `yang2014-quartetbased.3-rate-uniform-threshold/lean`
- Challenge: `palomar/RateThreshold/Challenge.lean`
- Solution: `palomar/RateThreshold/Solution.lean`
- Comparator: `palomar/RateThreshold/comparator.json`
- Metadata: `palomar/RateThreshold/formalization.yaml`
- Target count: **36**.
- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (`v4.37.0-rc1`).

The Challenge imports only the pure definition module `RateThreshold.Defs`; it imports no result proofs. Solution and Challenge have identical declaration headers. Canonical definitions are shared, so their types refer to the same objects.

Before submission, run:

```sh
python lean/scripts/sync_targets.py --check
python checks/verify.py
python checks/verify_balanced.py
python checks/balanced_certificate.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RateThreshold/comparator.json
```

A functioning standard Comparator sandbox is required; do not bypass its isolation. Standard permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. Runtime confirmation remains pending. Intentional holes appear only in the Challenge.

`checks/package.py` creates `submission.zip`, a content manifest and checksum. The archive contains the manuscript, proof sources, checks and metadata. A successful archive hash or static source comparison does not imply kernel acceptance.

## Archive and local audit

The ready-to-upload file is `submission.zip`; it preserves every relative path above. `manifest.json` records SHA-256 for each included source and `submission.sha256` records the archive checksum. Run `python checks/static_review.py` for package consistency, then `python checks/package.py` to regenerate after an edit. The static checker needs Python 3.11+, PyYAML and jsonschema; exact arithmetic checks use the standard library.

## Follow-up extension

Overall catalogue status: **Partial**. The package now closes the complete positive-length JC paired-cherry family `(a,a,b,b)`, with exact iff `c=100/3` and `s≥(a+b)/6`. It includes an explicit positive polynomial certificate and finite mixtures using the source's post-mixture minima. General unequal pendants and larger networks remain open. The coordinating agent will refresh the PDF and archive after the new source review; previous archive checksums do not cover these edits.
