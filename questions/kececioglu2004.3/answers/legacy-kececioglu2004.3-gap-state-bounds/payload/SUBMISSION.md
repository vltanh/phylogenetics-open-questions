# Palomar package

The directory follows the requested Fischer reference layout. `submission.zip`
contains the complete manuscript, pinned Lean project, independent interfaces,
metadata, exact checks, license and source manifest. It is prepared for downstream
verification; it has not been submitted or accepted.

After extraction, use project path `lean` with:

- Challenge: `GapShapes.Challenge`
- Solution: `GapShapes.Solution`
- Comparator: `palomar/GapShapes/comparator.json`
- Metadata: `palomar/GapShapes/formalization.yaml`

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/GapShapes/comparator.json
```

These Lean commands have **not** been run. The dependencies are pinned to Lean
and Mathlib `v4.37.0-rc1`. The independent Challenge has intentional proof targets;
the canonical library and Solution contain complete proof drafts without
admissions or custom axioms. The permitted axiom list is `propext`,
`Quot.sound`, and `Classical.choice`.

`lean/scripts/sync_interfaces.py` generates the independent source interfaces
from the canonical modules and checks exact agreement. Target statements and
definitions are preserved; Solution contains the proof-source replay. Challenge
does not import the implementation library. The static source check does not
substitute for the official Comparator.

The exact finite checkers use Python's standard library. The metadata/package
validator also requires PyYAML and jsonschema; install them with
`python3 -m pip install PyYAML jsonschema` in your Python environment.

Run `python3 checks/package.py` to regenerate the deterministic archive, or
`python3 checks/package.py --check` to check its payload and source hashes.
The archive checksum is recorded in `submission.sha256`.
