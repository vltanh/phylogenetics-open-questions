# Palomar submission package

**Mathematical status: Claimed. Formalization coverage: Partial. Lean verification: source-reviewed, uncompiled.**

The submission contains 26 independently stated formal targets. They prove the finite clade-packing and numerical/limit implications described in `FORMALIZATION.md`, with their structural inputs made explicit. They do not constitute a completed literal-graph formalization of the original conjecture. Do not register the conditional limit target as the unrestricted graph theorem without its outstanding bridge obligations.

## Coordinates

- Repository: `https://github.com/vltanh/phylogenetics-open-questions`
- Branch: `research/distance-fiorini2012-cycle-gap-20261129`
- Project path: `fiorini2012.1-cycle-bme-tsp-gap/lean`
- Challenge: `palomar/CycleBME/Challenge.lean`
- Solution: `palomar/CycleBME/Solution.lean`
- Comparator: `palomar/CycleBME/comparator.json`
- Metadata: `palomar/CycleBME/formalization.yaml`
- Lean/Mathlib: `v4.37.0-rc1`, with exact dependency commits in `lake-manifest.json`.

Use the final published PR commit as the immutable revision when submitting. No revision is invented in this document.

## Reproduce and verify

```sh
python3 checks/verify.py --optima
python3 lean/scripts/sync_interfaces.py --check
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The first two commands were run. The three Lean commands are the next verification gates; they were not run during preparation. `scripts/Audit.lean` prints axiom dependencies for inspection. Supply the included Comparator configuration to the current Palomar verification environment. This Mathlib-only project does not vendor or install the Comparator executable, and no service-specific invocation is claimed to run from the bare archive. The configuration enables independent NanoDa checking and permits only the standard axioms; those checks remain unexecuted.

## Archive

`python3 checks/package.py` recreates `submission.tar.gz` with deterministic paths/timestamps and records every archived member in `submission-manifest.sha256`. The archive excludes itself, auxiliary TeX products, bytecode, and build/cache directories. It includes the paper PDF/source, proof sources, independent interfaces, exact checks, dependency pins, metadata, documentation and license.

No external Palomar submission, registry acceptance, source-author contact, or human review has been made.
