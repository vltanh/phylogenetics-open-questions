# Standalone verification and submission

All local verification passed on December 1, 2026. The package remains
**Claimed**: a complete unpublished answer to `choi2020.1`, with the exact
formal boundary documented in [docs/VERIFICATION.md](docs/VERIFICATION.md).

From the package root, with SymPy, PyYAML, and jsonschema available:

```sh
python3 checks/verify.py
python3 checks/audit.py
python3 checks/package.py --check
```

From `lean/`, using its pinned Lean/Mathlib versions:

```sh
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/CherryTV/comparator.json
```

The build compiles all canonical modules and the standalone Challenge/Solution.
The audit prints all 18 canonical target dependencies and rejects unpermitted
axioms in every library/Solution declaration. Comparator accepts the unchanged
18 targets with both NanoDa and Lean kernels. `Challenge.lean` and
`Solution.lean` independently import only Mathlib and use identical copied
definitions. Only the Challenge has the 18 intentional proof holes.

The standalone `submission.zip` contains source, manuscript PDF, metadata,
checks, and `checks/MANIFEST.sha256`; `submission.sha256` records its digest.
After any edit, regenerate with `python3 checks/package.py` and verify with
`--check`. External Palomar acceptance, registry publication, and human expert
review have not occurred.
