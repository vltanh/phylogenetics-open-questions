# Palomar submission package: monod2026.4

**Result status: Partial.** Exact star-centered laws and a resolved-center normalizer limit on the ultrametric fan are addressed. The wider palm-tree distribution and central-limit programme remains open.

This directory follows `fischer2025-perfect.3-fixing-taxon-extremum`. Its archive includes the paper, pinned Lean project, independent Challenge/Solution, metadata, sampler, checks, and license.

| Field | Value |
| --- | --- |
| Repository | `https://github.com/vltanh/phylogenetics-open-questions` |
| Branch | `research/monod2026-4-radial-distributions-20261129` |
| Project path | `monod2026.4-radial-distributions/lean` |
| Challenge module | `RadialDistributions.Challenge` |
| Solution module | `RadialDistributions.Solution` |
| Comparator config, relative to project | `palomar/RadialDistributions/comparator.json` |
| Registry metadata, relative to project | `palomar/RadialDistributions/formalization.yaml` |
| Lean / Mathlib release | `v4.37.0-rc1` |
| Paper | `docs/paper.pdf`, `docs/paper.tex` |
| Source question | `source-question.json` |

## Review and formal boundary

Mathematical and Lean-source review by the research and coordinating agents found no concrete mathematical defect. A third agent independently checked all eight library modules against the paper and formal targets, including the disclosed atlas, Tonelli, and sampler boundaries. Independent exact and numerical checks passed. Literal static checks confirm 26 matching target signatures and independent definitions. The six-page PDF was rebuilt and visually reviewed after the final source freeze. The project is **uncompiled**: no elaboration, kernel verification, executable axiom audit, Comparator/NanoDa run, or human review is claimed. No Palomar submission has occurred.

The library proves actual chart-volume formulas and the center limit. It explicitly uses the classical ultrametric atlas as a generic finite rank-map interface, and defines the normalizer through its standard layer-cake representation. The paper supplies the Tonelli identification with the kernel integral. Standard Gamma–Dirichlet disintegration and random-number implementation are outside the formal core. The permitted standard axioms listed in metadata await an executed dependency audit.

## Archive integrity

From the question directory, after the paper is built:

```bash
python3 checks/package_submission.py
python3 checks/package_submission.py --check
sha256sum -c MANIFEST.sha256
sha256sum -c palomar-submission.zip.sha256
```

The manifest covers source files, the sampler, and the PDF. The archive includes the manifest; a separate SHA-256 file covers the archive. Build caches and TeX intermediates are excluded.

## Prepared next-stage commands

These commands are provided for future verification and have not been run:

```bash
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/RadialDistributions/comparator.json
```

Comparator and its sandbox dependencies must be installed for the last command. Static source checks and exact geometry checks do not replace this stage.
