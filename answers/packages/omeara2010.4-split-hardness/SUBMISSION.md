# Reproducing the species-split proofs

The [paper](docs/paper.pdf) and [statement map](VERIFICATION.md) describe the finite reductions. The canonical definitions in `lean/SpeciesSplit/Defs.lean` are shared with the standalone Challenge. Its theorem placeholders specify the tasks. The Solution imports the scoring proofs.

Run from the package directory with PyYAML and jsonschema installed for metadata validation.

```sh
python -B checks/verify.py
python -B lean/scripts/sync_challenge_defs.py --check
python -B lean/scripts/check_package.py
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/SpeciesSplit/comparator.json
```

The local Comparator replay uses Lean, NanoDa and verified Con-Ron. The permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

Run `python -B lean/scripts/build_submission.py` from the package directory to generate `palomar-submission.zip` and verify the payload with `sha256sum -c SHA256SUMS.txt`.
