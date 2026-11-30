# Palomar submission package

This package is prepared for submission review; no registry upload or acceptance is claimed. Its formal status is **source-reviewed, uncompiled**. All mathematical statements have complete source proofs, but Lean and Comparator execution remain pending.

## Project coordinates

| Field | Value |
| --- | --- |
| Question | `thorne1991.2` |
| Project path within repository | `thorne1991.2-finite-feature-convergence/lean` |
| Challenge module | `TKFConvergence.Challenge` |
| Solution module | `TKFConvergence.Solution` |
| Target namespace | `TKFConvergenceChallenge` |
| Comparator config relative to project | `palomar/TKFConvergence/comparator.json` |
| Metadata relative to project | `palomar/TKFConvergence/formalization.yaml` |
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib commit | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Theorem targets / compared definitions | 25 / 26 |

The archive `submission/tkf91-convergence-palomar.zip` contains the entire question directory, including the paper, proof sources, challenge and solution, dependency pins, schema, checks, reports, instructions, and license. It excludes only caches and the archive itself. `submission/MANIFEST.sha256` records the archived source/artifact files; `submission/SHA256SUMS` records the archive hash.

## Reproduce the source package without Lean

From the question directory:

```sh
python3 scripts/sync_palomar.py --check
python3 checks/package_audit.py
python3 checks/exact_checks.py --output checks/results.json
bash scripts/build_paper.sh
python3 scripts/build_submission.py
```

The exact checks use Python's standard library. Package metadata validation uses PyYAML and jsonschema. PDF generation uses pdfLaTeX and Poppler. The archive builder uses fixed timestamps and ordering, so its output is byte-identical for identical input files. A fresh PDF build can change PDF timestamps; archive reproducibility is relative to the supplied PDF bytes.

## Later formal validation

These commands are provided for the registry/reviewer and were **not run** in this draft:

```sh
cd lean
lake exe cache get
lake build
lake env lean Audit.lean
lake env lake comparator --config=palomar/TKFConvergence/comparator.json
```

Comparator must be installed/configured in the review environment, with its sandbox requirements satisfied. Challenge intentionally contains 25 theorem holes; Solution and the ordinary proof library contain none. The Comparator compares each target against the independently stated Challenge and also checks the listed concrete definitions. Its permitted axiom set is `propext`, `Quot.sound`, `Classical.choice`; the prepared source audit has not measured actual axiom use.

## Authorship and scope fields

Metadata identifies the artifact as AI-generated and agent-reviewed, with no human authorship assigned and no source-author endorsement. The repository maintainer can assign submission responsibility when submitting. Do not change the uncompiled/kernel-unverified fields without actually running the corresponding checks.

The contribution is a specific original-model factorization, count bound, compact attainment treatment, boundary witness, and explicitly specified convergent indirect method. General finite Viterbi convergence and finite-feature methods are credited as existing work. The paper does not claim to prove convergence of the original numerical Nelder–Mead implementation.
