# Prepared Palomar package

`source.tar.gz` contains the complete question directory, with a deterministic
SHA-256 manifest. Its hash is recorded separately in `source.tar.gz.sha256`.

The submission entry point is `lean/palomar/ReverseIndices/formalization.yaml`.
The independent Challenge and Solution are configured by the adjacent
`comparator.json`. The Lean and Mathlib versions are pinned in `lean/`.

The canonical proofs and independent Solution contain no intentional holes or
custom axioms. The Challenge deliberately contains one proof goal per target.
Source checks compare every copied definition and literal theorem statement.

Prepare or check the exact archive:

```sh
python submission/build.py
python submission/build.py --check
```

Downstream verification, **not performed during preparation**:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

Then run the configured Comparator/NanoDa workflow in the submission environment.
The audit rejects any transitive axiom beyond `propext`, `Quot.sound`, and
`Classical.choice`. The complete source package is prepared for submission;
no external submission or acceptance is asserted.
