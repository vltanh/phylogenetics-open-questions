# Palomar submission package

The package follows the repository's `fischer2025-perfect.3-fixing-taxon-extremum` layout. It contains the draft paper, 18 exact Challenge statements, Solution wrappers, concrete proof modules, pinned dependencies, metadata, Comparator configuration, and a prepared axiom audit.

## Current status

- Mathematical argument and Lean source reviewed by AI agents.
- Exact rational Python checks and textual definition/header alignment executed and passed.
- **No Lean compilation, elaboration, kernel, Comparator, NanoDa, or axiom-audit execution.**
- No Palomar submission has been made.
- The whole network theorem is explicitly paper-only. Only finite statements 1–5 are submission targets.
- Challenge: 18 intended `sorry` placeholders; proof modules and Solution: zero admissions and zero added source axioms.

## Included files

| Purpose | Path |
| --- | --- |
| Paper | `docs/paper.tex`, `docs/paper.pdf` |
| Proof library | `lean/CorrelatedToB/` |
| Challenge | `lean/palomar/CorrelatedToB/Challenge.lean` |
| Solution | `lean/palomar/CorrelatedToB/Solution.lean` |
| Comparator | `lean/palomar/CorrelatedToB/comparator.json` |
| Metadata | `lean/palomar/CorrelatedToB/formalization.yaml` |
| Version pins | `lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json` |
| Target inventory | `lean/scripts/targets.json` |
| Textual source check | `lean/scripts/check_sources.py` |
| Prepared, unexecuted axiom audit | `lean/scripts/Audit.lean` |

The Challenge is independent of the proof imports: it contains the exact shared definition block followed by the target statements. The Solution imports `CorrelatedToB.Main` and proves the same statements using the supplied lemmas. The Comparator permits only `propext`, `Quot.sound`, and `Classical.choice`, with NanoDa enabled for a future actual verification run.

## Commands for later validation

The following commands are documented for the reviewer and **were not run**:

```sh
cd lean
lake build CorrelatedToB Palomar
lake env lean scripts/Audit.lean
```

Then run the installed Palomar Comparator on `palomar/CorrelatedToB/comparator.json` using that installation's documented command. No unsupported Comparator command-line syntax is invented here. Resolve any elaboration or API issues before claiming kernel verification. Submit the accompanying metadata and paper only after the reviewer has accepted the explicit formalization boundary.

The code's metadata records `in-progress` alignment because the supplied proofs remain uncompiled. Its `sorry_count` includes only the intentional Challenge placeholders; the source audit separately reports zero proof admissions. Do not change either status to verified merely because text checks pass.
