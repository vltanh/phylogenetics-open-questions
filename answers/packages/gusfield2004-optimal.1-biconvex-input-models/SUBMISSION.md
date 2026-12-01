# Verified local package

**Catalogue status: Partial. Formal oracle advance: verified.** All ten original targets pass the pinned build, NanoDa and the default Lean kernel. The enforcing audit covers 235 public/private declarations and permits only the three standard axioms. The literal unspecified-representation source question remains open; prior O(v+e) algorithms are qualified literature background. No external registry submission or acceptance is claimed.

The standalone archive is `palomar-submission.zip`, with `MANIFEST.sha256` and `palomar-submission.zip.sha256`. `python3 checks/build_package.py` recreates them; `python3 checks/check_package.py` checks source/interface consistency, official metadata schema, manifest and actual ZIP member bytes, hashes and CRCs. PyYAML and jsonschema are needed for the latter; the exact mathematical checker uses only the standard library.

```sh
python3 checks/verify.py
python3 lean/scripts/sync_interfaces.py --check
python3 checks/check_package.py
cd lean
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/BiconvexInput/comparator.json
```

These local checks passed. The integrated project path is `drafts/gusfield2004-optimal.1-biconvex-input-models/lean`, or `lean/` within the unpacked standalone directory. Metadata and configuration are under `palomar/BiconvexInput/` relative to that root. The independent Challenge and Solution must not be imported together. See VERIFICATION.md and docs/PAPER_LEAN_MAP.md for the finite-randomness and approximation boundaries. The PDF was rebuilt with Tectonic and visually inspected.
