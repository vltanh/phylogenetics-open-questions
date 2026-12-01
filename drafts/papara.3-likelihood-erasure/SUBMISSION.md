# Palomar handoff

- Question: `papara.3`.
- Project path: `drafts/papara.3-likelihood-erasure/lean`.
- Challenge: `lean/palomar/PaparaErasure/Challenge.lean`.
- Solution: `lean/palomar/PaparaErasure/Solution.lean`.
- Comparator: `lean/palomar/PaparaErasure/comparator.json`.
- Metadata: `lean/palomar/PaparaErasure/formalization.yaml`.
- 31 targets; Challenge imports only Mathlib and contains concrete definitions copied from the implementation. Intentional holes occur only in Challenge.
- Lean/Mathlib: `v4.37.0-rc1`; Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`; complete dependency manifest included.

All 31 targets passed the pinned build and default-kernel Comparator. The kernel axiom audit checked the original library and the independent Solution replay.

## Reproduce the checks

From the question directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync.py --check
cd lean
lake exe cache get
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env lean -j1 scripts/Audit.lean
LEAN_NUM_THREADS=1 lake comparator --config=palomar/PaparaErasure/comparator.json
```

The permitted axioms are `propext`, `Quot.sound`, and `Classical.choice`. The shipped configuration requests NanoDa verification. The local default-kernel run used a temporary copy because NanoDa was unavailable:

```sh
config=$(mktemp --suffix=.json)
jq '.enable_nanoda=false' palomar/PaparaErasure/comparator.json > "$config"
LEAN_NUM_THREADS=1 lake comparator --config="$config"
rm "$config"
```

## Archive

Run `python3 checks/make_submission.py` after every source change. The script writes `submission.tar.gz`, `PAYLOAD_SHA256SUMS.txt`, and `submission.sha256`; all archive members are byte-checked against the working source. The archive contains the paper, proofs, submission metadata, source/audit notes and checks. It does not include third-party source snapshots, build caches or unpublished external documents.
