# Palomar draft — erdos2019-all.1 (dependent stacked package)

**Not an independent formalization of the graph construction.** The script imports and reuses the claimed results of draft PR #466. Fetch that dependency at exactly commit `94d5b06e19b3b2e0822c35aec58b15c43fbe75ac`, or keep the parent branch present and unmodified in the repo working tree. A compatible sibling directory is required:

```
phylogenetics-open-questions/
  erdos2019-all.2-linear-cfi-counterexamples/lean/ ...
  erdos2019-all.1-intermediate-excess/lean/ ...
```

The local `lean/lakefile.toml` references the sibling path `../../erdos2019-all.2-linear-cfi-counterexamples/lean`. Lean toolchain: v4.37.0-rc1; Mathlib revision: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (in the upstream project's dependency lock). This arrangement follows the stacked GitHub PR base branch; no assumptions are silently copied into the proof library.

## Source and package checks

```
python3 checks/verify.py
python3 checks/build_submission.py --check
sha256sum -c submission.zip.sha256
```

Before external submission, in the `lean/` directory with the sibling project available, run `lake exe cache get`, `lake build`, `lake env lean scripts/Audit.lean` and the comparator with `palomar/IntermediateExcess/comparator.json`, plus v0.4 metadata schema validation. The Challenge has three intentional target holes and imports the upstream `LinearCFI` definitions. The Solution has no intended holes or added axioms.

**No such Lean/Comparator execution, human review, external Palomar submission or acceptance was performed.** Source checks alone do not certify elaboration or kernel proofs.
