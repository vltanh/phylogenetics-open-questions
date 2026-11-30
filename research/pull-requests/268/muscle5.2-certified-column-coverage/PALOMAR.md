# Palomar preparation

- Project: `lean/`.
- Independent Challenge: `lean/palomar/EnsembleCoverage/Challenge.lean`.
- Standalone Solution: `lean/palomar/EnsembleCoverage/Solution.lean`.
- Comparator configuration and v0.4 metadata are adjacent to these files.
- Manuscript: `docs/paper.tex` and `docs/paper.pdf`.
- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with transitive dependencies pinned in `lean/lake-manifest.json`.

The interface has **77 proof targets**. Five row-embedding construction lemmas remain fully proved in Challenge because the literal alignment definition uses them to fill its validity fields. All finite-tape instances and independent model definitions are copied unchanged. Challenge imports only Mathlib; Solution repeats the actual source proofs against the same independent definitions. It does not assume conditional calibration or a valid-alignment realization as a substitute for proving them.

`lean/scripts/sync_interfaces.py` checks exact theorem headers, all copied model bodies, the solution scripts, helper preservation, and absence of admissions in the canonical/Solution files. These are source checks, not a Lean parser, elaborator, or kernel.

## Downstream verification

The current artifact is a source-reviewed, **uncompiled** proof draft. The following commands are for a separately prepared pinned Palomar environment and have **not** been run:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_interfaces.py --check
lake env lake comparator --config=palomar/EnsembleCoverage/comparator.json
```

The verification environment must supply Comparator and its normal sandbox. No external submission, sandbox bypass, or claim of acceptance is included.

The four numbered paper results map to full literal statements, including the actual finite seed-tape law, the concrete union-update policy, position-column universe cardinality, and actual ordered alignments realizing the counterexample. `docs/paper-lean-map.json` identifies all targets and the construction helpers. Python implementation refinement, executable determinism, the operating-system sampler, and the MUSCLE engine remain outside the Lean boundary.

## Reproducible complete archive

From this question directory:

```sh
python3 checks/verify.py
python3 checks/counterexample.py
python3 checks/integration_check.py checks/converge.py
python3 lean/scripts/sync_interfaces.py --check
python3 checks/package.py
python3 checks/package.py --check
sha256sum -c submission.sha256
```

`submission.zip` retains this directory as its root and contains the full paper, runtime/checks, observed integration report, Lean project, independent interfaces, metadata, and a SHA-256 manifest. ZIP timestamps are fixed, making rebuilding deterministic. Build caches, TeX intermediates, and the archive/checksum itself are excluded from its content members. Human source-fidelity and publication-priority review remain outstanding.
