# Linked terrace verification

The package for `sanderson2020.1` covers positive shared internal branch lengths. Its rooted gene-topology application assumes the encoder and marginal conditions in the paper.

Run the following commands from `lean/` with the pinned dependencies installed.

```sh
lake exe cache get
lake build
python scripts/sync_submission.py --check
lake env lean scripts/Audit.lean > audit-output.txt
python scripts/check_axioms.py audit-output.txt
lake comparator --config=palomar/LinkedTerraces/comparator.json
```

The pinned library and Solution pass the Lean build and axiom audit. Local Comparator accepts the Solution against the Challenge with Lean, NanoDa and verified Con-Ron.
