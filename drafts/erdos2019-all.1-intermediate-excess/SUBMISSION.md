# Palomar draft — erdos2019-all.1 (dependent stacked package)

The project imports the compiled `LinearCFI` library from PR #466, integrated at commit `dacac1bb`. Use the two sibling packages from the repository checkout.

```
phylogenetics-open-questions/drafts/
  erdos2019-all.2-linear-cfi-counterexamples/lean/
  erdos2019-all.1-intermediate-excess/lean/
```

The local `lean/lakefile.toml` references the sibling path `../../erdos2019-all.2-linear-cfi-counterexamples/lean`. Lean toolchain: v4.37.0-rc1; Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (in the upstream project's dependency lock). The dependency is resolved using the sibling directory in the repository.

## Source and package checks

```
python3 checks/verify.py
python3 checks/build_submission.py --check
sha256sum -c submission.zip.sha256
```

Before external submission, in the `lean/` directory with the sibling project available, run `lake exe cache get`, `lake build`, `lake env lean scripts/Audit.lean` and the comparator with `palomar/IntermediateExcess/comparator.json`, plus v0.4 metadata schema validation. The Challenge has three intentional target holes and imports the upstream `LinearCFI` definitions. The Solution has no intended holes or added axioms.

All three Solution targets passed the pinned Lean build and standard axiom audit. Comparator, NanoDa, human review, and external Palomar submission remain pending.
