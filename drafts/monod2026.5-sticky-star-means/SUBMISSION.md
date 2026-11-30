# Palomar submission package: monod2026.5

This directory follows `fischer2025-perfect.3-fixing-taxon-extremum`. The archive contains the complete question directory, including the paper, pinned Lean project, independent Challenge, Solution, metadata, checks, and license.

**Result status: Partial.** The draft covers every exchangeable ultrametric probability law with finite second moment, plus a robust open family of fully binary clock-tree samples. General nonexchangeable laws and arbitrary nonclock perturbations remain open. The independent submission has **38 targets**.

| Field | Value |
| --- | --- |
| Repository | `https://github.com/vltanh/phylogenetics-open-questions` |
| Branch | `main` |
| Project path in repository | `drafts/monod2026.5-sticky-star-means/lean` |
| Project path after extracting archive | `monod2026.5-sticky-star-means/lean` |
| Challenge module | `StickyStar.Challenge` |
| Solution module | `StickyStar.Solution` |
| Comparator configuration, relative to project | `palomar/StickyStar/comparator.json` |
| Registry metadata, relative to project | `palomar/StickyStar/formalization.yaml` |
| Lean and Mathlib release | `v4.37.0-rc1` |
| Paper | `docs/paper.pdf` and `docs/paper.tex` |
| Source question snapshot | `source-question.json` |

## Review status

The mathematical arguments and Lean source were reviewed by the research agent, the coordinating agent, and an agent assigned to a different question. Both the coordinating agent and the independent centroid agent read the arbitrary-ultrametric orbit and population modules. Exact computational checks passed, including arbitrary tree shapes, exchangeable mixtures, the all-star case, and hypothesis-breaking controls. Static checks confirmed all 38 independent target signatures, permitted source declarations, and the v0.4 metadata schema. The PDF and archive reflect the final source.

The pinned Lean build passed. The local axiom audit checked all 38 proof-library theorems and their 38 Solution counterparts against the permitted standard axioms. The independent Challenge has the 38 intentional target holes. The manuscript and README give the formal scope and classical-background interfaces. Comparator, NanoDa, independent human review, and Palomar submission are pending.

## Archive integrity

Run these commands from the question directory:

```bash
python3 checks/package_submission.py --check
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-submission.zip.sha256
```

`MANIFEST.sha256` covers the source files and PDF. The ZIP includes that manifest; its separate SHA-256 file covers the ZIP itself. Build caches, TeX intermediates, and the archive itself are excluded from the archive inputs. Rebuild it after an edit with `python3 checks/package_submission.py`.

## Local verification commands

After extracting the archive, run the following commands from its question directory.

```bash
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

See [the README](README.md) for mathematical scope and exact computational reproduction commands.
