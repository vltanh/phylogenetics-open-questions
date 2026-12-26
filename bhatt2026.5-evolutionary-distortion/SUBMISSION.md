# Palomar submission package: bhatt2026.5

**Result status: Partial.** The stated calibrated kernel classes are characterized; a general biological interpretation for arbitrary evolutionary models remains open.

This directory follows `fischer2025-perfect.3-fixing-taxon-extremum`. The archive contains the complete question directory: paper, pinned Lean project, independent Challenge, Solution, metadata, exact checks, reference calculator, and license.

| Field | Value |
| --- | --- |
| Repository | `https://github.com/vltanh/phylogenetics-open-questions` |
| Branch | `research/bhatt2026-5-evolutionary-distortion-20261129` |
| Project path in repository or extracted archive | `bhatt2026.5-evolutionary-distortion/lean` |
| Challenge module | `EvolutionaryDistortion.Challenge` |
| Solution module | `EvolutionaryDistortion.Solution` |
| Independent targets | 26 |
| Comparator configuration, relative to project | `palomar/EvolutionaryDistortion/comparator.json` |
| Registry metadata, relative to project | `palomar/EvolutionaryDistortion/formalization.yaml` |
| Lean and Mathlib release | `v4.37.0-rc1` |
| Paper | `docs/paper.pdf` and `docs/paper.tex` |
| Source question snapshot | `source-question.json` |

## Review status and mathematical scope

The authoring research agent, coordinating research agent, and an independent mathematical/source reviewer examined the argument and Lean sources. Exact independent mathematical checks passed. Static checks confirmed all 26 literal target signatures, the independent shared definitions, absence of source proof holes outside Challenge, and v0.4 metadata validity. The coordinating agent built the PDF.

The proof draft is **uncompiled**. Lean elaboration, kernel verification, executable axiom auditing, Comparator/NanoDa verification, and independent human review remain pending. Intended `sorry` placeholders occur only in Challenge; the theorem library and Solution have no source proof holes or custom axioms. This is a prepared submission draft; nothing has been submitted to Palomar.

The formal targets cover sharp common-diameter tree calibration, its scalar necessity and derivative criterion, monotone projective rigidity, finite rate-mixture constants and limits, positive-tree obstructions, gamma saturation, and sharp deterministic observation-error inversion. The standard CTMC spectral identity, gamma Laplace transform, and Hoeffding concentration theorem are credited background. Positive calibration bounds require the same **physical diameter** for both underlying trees and a shared evolutionary model. No general interpretation for arbitrary rate measures, unknown models, or nonclock evolution is claimed. The decimal calculator reports rounded approximations rather than certified outward interval endpoints.

## Self-contained static and mathematical checks

Run from this question directory:

```bash
python3 -m pip install -r requirements.txt
python3 checks/source_audit.py
python3 checks/verify.py
python3 checks/calibrate.py checks/example.json
```

The static audit invokes `lean/scripts/sync_challenge.py --check`, compares the shared definitions and all target signatures, strips nested Lean comments before scanning for forbidden source declarations, and validates metadata against the bundled v0.4 schema. It does not run Lean. The independent exact checker uses Python's standard library and rigorous rational logarithm enclosures. The reference calculator is a separate rounded numerical implementation.

## Archive integrity

```bash
python3 checks/package_submission.py --check
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-submission.zip.sha256
```

`MANIFEST.sha256` covers the sources and PDF. The ZIP includes the manifest; its separate SHA-256 file covers the ZIP itself. Build caches, TeX intermediates, and the archive itself are excluded from the archive inputs. Rebuild after an edit with `python3 checks/package_submission.py`.

## Prepared verification commands

After extracting the archive, use the project path above. These commands are provided for the next verification stage and **have not been run**:

```bash
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/EvolutionaryDistortion/comparator.json
```

Comparator and its sandbox dependencies must be available for the final command. The Comparator configuration permits only `propext`, `Quot.sound`, and `Classical.choice`, pending an executable audit. See `README.md` for the mathematical results, exact-check counts, and limitations.
