# Palomar submission package for lin2017.5

**Result status: Partial.** General arbitrary-data hardness is established; fixed-rank and ultrametric-only regression remain open.

The archive contains the paper, pinned Lean project, independent Challenge, Solution, metadata, finite checks, and license.

| Field | Value |
| --- | --- |
| Repository | `https://github.com/vltanh/phylogenetics-open-questions` |
| Branch | `main` |
| Project path in repository | `answers/packages/lin2017.5-hyperplane-hardness/lean` |
| Project path in the archive | `lin2017.5-hyperplane-hardness/lean` |
| Challenge module | `HyperplaneHardness.Challenge` |
| Solution module | `HyperplaneHardness.Solution` |
| Comparator configuration, relative to project | `palomar/HyperplaneHardness/comparator.json` |
| Registry metadata, relative to project | `palomar/HyperplaneHardness/formalization.yaml` |
| Lean and Mathlib release | `v4.37.0-rc1` |
| Paper | `docs/paper.pdf` and `docs/paper.tex` |
| Source question snapshot | `source-question.json` |

## Review status

The mathematical arguments and Lean source were reviewed by the research agent, the coordinating agent, and an agent assigned to a different question. Exact computational checks passed. Static checks confirmed the independent target signatures, permitted source declarations, and v0.4 metadata schema. The paper was built and every page visually inspected.

The pinned build and transitive axiom check passed. Lean, NanoDa, and verified con-ron accepted all 12 targets. The manuscript and README describe the scope of the formal results.

## Archive integrity

Run these commands from the question directory:

```bash
python3 checks/package_submission.py --check
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-submission.zip.sha256
```

`MANIFEST.sha256` covers the source files and PDF. The ZIP includes that manifest; its separate SHA-256 file covers the ZIP itself. Build caches, TeX intermediates, and the archive itself are excluded from the archive inputs. Rebuild it after an edit with `python3 checks/package_submission.py`.

## Lean build

After extracting the archive, open the Lean project directory above and run:

```bash
lake exe cache get
lake build
```
