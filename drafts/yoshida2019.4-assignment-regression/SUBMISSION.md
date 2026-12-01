# Palomar submission package: yoshida2019.4

**Result status: Claimed.** Exact global optimization is established for finite observations and every prescribed rank, including rank-valid presentations with missing (`−∞`) entries. The optimum has a finite presentation and is rational for rational data. This is a mathematical completion claim with exponential worst-case running time. All 27 formal targets pass independent Lean and NanoDa comparison; the pinned build and whole-library axiom audit pass. Independent human review remains pending.

This directory follows `fischer2025-perfect.3-fixing-taxon-extremum`. The archive contains the complete question directory, including the paper, pinned Lean project, independent Challenge, Solution, metadata, checks, and license.

| Field | Value |
| --- | --- |
| Repository | `https://github.com/vltanh/phylogenetics-open-questions` |
| Branch | `main` |
| Project path in repository or extracted archive | `drafts/yoshida2019.4-assignment-regression/lean` (repository), `yoshida2019.4-assignment-regression/lean` (archive) |
| Challenge module | `StiefelRegression.Challenge` |
| Solution module | `StiefelRegression.Solution` |
| Independent targets | 27 |
| Comparator configuration, relative to project | `palomar/StiefelRegression/comparator.json` |
| Registry metadata, relative to project | `palomar/StiefelRegression/formalization.yaml` |
| Lean and Mathlib release | `v4.37.0-rc1` |
| Paper | `docs/paper.pdf` and `docs/paper.tex` |
| Source question snapshot | `source-question.json` |

## Review status

The original mathematical arguments and Lean source were cross-reviewed by the research team. The new supported-switching, bounded-box completion, sparse/finite equivalence, and exact rational solver were reviewed by the authoring and coordinating agents. The paper explicitly distinguishes these formal targets from the standard LP/bit-complexity consequences and the elementary nested-infimum argument. Exact computational checks passed. Static checks confirmed the independent target signatures, permitted source declarations, and v0.4 metadata schema. The paper was built and every page visually inspected.

The pinned Lean project builds; all 27 independent target comparisons pass both Lean and NanoDa kernels. The target and enforced whole-library audits allow only `propext`, `Classical.choice`, and `Quot.sound`. The intended placeholders are confined to Challenge. Classical assignment strong duality stays an explicit hypothesis of completeness targets; rational LP attainment, bit complexity, literal-minor grouping and the nested-infimum step remain the documented paper/background boundaries. See [integration review](docs/REVIEW.md). Nothing has been submitted to the Palomar registry.

## Archive integrity

Run these commands from the question directory:

```bash
python3 checks/package_submission.py --check
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-submission.zip.sha256
```

`MANIFEST.sha256` covers the source files and PDF. The ZIP includes that manifest; its separate SHA-256 file covers the ZIP itself. Build caches, TeX intermediates, and the archive itself are excluded from the archive inputs. Rebuild it after an edit with `python3 checks/package_submission.py`.

## Prepared verification commands

After extracting the archive, use the project path above. These checks were executed during integration and can be reproduced:

```bash
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/StiefelRegression/comparator.json
```

Comparator and its sandbox dependencies must be available for the final command. The metadata records the allowed dependencies confirmed by the executable audit. See `README.md` for the mathematical results, limitations, and exact computational reproduction commands.
