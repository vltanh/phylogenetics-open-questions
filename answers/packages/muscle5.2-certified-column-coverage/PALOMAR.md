# Palomar preparation

- Project in the repository: `answers/packages/muscle5.2-certified-column-coverage/lean`.
- Standalone project: `lean/`.
- Independent Challenge: `lean/palomar/EnsembleCoverage/Challenge.lean`.
- Standalone Solution: `lean/palomar/EnsembleCoverage/Solution.lean`.
- Comparator configuration and v0.4 metadata are adjacent to these files.
- Manuscript: `docs/paper.tex` and `docs/paper.pdf`.
- Lean: `leanprover/lean4:v4.37.0-rc1`.
- Mathlib: `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, with transitive dependencies pinned in `lean/lake-manifest.json`.

The row-embedding construction lemmas needed by the literal alignment definition have proofs in the independent Challenge. All finite-tape instances and independent model definitions are copied unchanged. Challenge imports only Mathlib; Solution repeats the actual source proofs against the same independent definitions. The finite product law and alignment realization are proved.

`lean/scripts/sync_interfaces.py` checks exact theorem headers, all copied model bodies, the solution scripts, helper preservation, and absence of admissions in the canonical/Solution files. The comparison is a source synchronization check.

## Lean verification

The [verification record](STATUS.md) describes the build and kernel checks.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_interfaces.py --check
PATH="$(dirname "$(elan which lean)"):$PATH" lake env lake comparator --config=palomar/EnsembleCoverage/comparator.json
```

The numbered paper results map to full literal statements, including the actual finite seed-tape law, the concrete union-update policy, position-column universe cardinality, and actual ordered alignments realizing the counterexample. `docs/paper-lean-map.json` identifies all targets and the construction helpers. Python implementation refinement, executable determinism, the operating-system sampler, and the MUSCLE engine remain outside the Lean boundary.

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

`submission.zip` retains this directory as its root and contains the full paper, runtime/checks, observed integration report, Lean project, independent interfaces, metadata, and a SHA-256 manifest. ZIP timestamps are fixed, making rebuilding deterministic. Build caches, TeX intermediates, and the archive/checksum itself are excluded from its content members. The original package is pinned at [PR #268, revision `28748c632bb4ddde1898ccfdb69646de0372cb44`](https://github.com/vltanh/phylogenetics-open-questions/tree/28748c632bb4ddde1898ccfdb69646de0372cb44).
