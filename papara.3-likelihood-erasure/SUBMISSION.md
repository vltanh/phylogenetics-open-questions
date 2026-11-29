# Palomar handoff

- Question: `papara.3`.
- Project path: `papara.3-likelihood-erasure/lean`.
- Challenge: `lean/palomar/PaparaErasure/Challenge.lean`.
- Solution: `lean/palomar/PaparaErasure/Solution.lean`.
- Comparator: `lean/palomar/PaparaErasure/comparator.json`.
- Metadata: `lean/palomar/PaparaErasure/formalization.yaml`.
- 31 targets; Challenge imports only Mathlib and contains concrete definitions copied from the implementation. Intentional holes occur only in Challenge.
- Lean/Mathlib: `v4.37.0-rc1`; Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`; complete dependency manifest included.

The source package is prepared for Palomar verification. **It has not been submitted or kernel-checked.** The user's instruction permitted an uncompiled proof draft. Successful source synchronization does not replace elaboration, comparison, or an axiom audit.

## Run before external submission

From the question directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PaparaErasure/comparator.json
```

Comparator/NanoDa and its sandbox/runtime must be installed and available in the submission environment. Check that only the standard Lean axioms `propext`, `Quot.sound`, `Classical.choice` occur, and that every target matches the Challenge. These commands are a pending handoff, not reported successful runs.

## Archive

Run `python3 checks/make_submission.py` after every source change. The script writes `submission.tar.gz`, `PAYLOAD_SHA256SUMS.txt`, and `submission.sha256`; all archive members are byte-checked against the working source. The archive contains the paper, proofs, submission metadata, source/audit notes and checks. It does not include third-party source snapshots, build caches or unpublished external documents.
