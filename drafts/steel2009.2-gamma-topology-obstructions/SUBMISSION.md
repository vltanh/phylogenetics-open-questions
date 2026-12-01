# Palomar submission package

Archive: [`palomar-submission.zip`](palomar-submission.zip). Use
`drafts/steel2009.2-gamma-topology-obstructions/lean` in the repository, or
`steel2009.2-gamma-topology-obstructions/lean` in the extracted archive.

The package follows `fischer2025-perfect.3-fixing-taxon-extremum` and supplies:

- `palomar/GammaTopology/Challenge.lean`: independent Mathlib-only statements and canonical definitions;
- `palomar/GammaTopology/Solution.lean`: matching statements with kernel-checked proofs;
- `palomar/GammaTopology/comparator.json`: 17 targets, explicit permitted standard axioms, NanoDa enabled;
- `palomar/GammaTopology/formalization.yaml`: schema-valid v0.4 metadata;
- pinned Lean/Mathlib dependencies, manuscript PDF and TeX, exact checks, and audit scripts.

Paths in this list are relative to `lean/`. The archive includes the full question directory.
`SHA256SUMS` covers the payload; the separate archive checksum covers the ZIP.

## Submission status

All 17 targets passed the pinned build, the axiom audits and the shipped Comparator in both
NanoDa and the default Lean kernel. The Challenge fixes the model definitions and leaves the
target proofs open.

## Reproduce checks

From the extracted question directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge.py --check
python3 checks/package.py --check
```

From its `lean/` directory, reproduce the formal checks.

```sh
lake exe cache get
export LEAN_NUM_THREADS=1
export PATH="$(lean --print-prefix)/bin:$PATH"
lake build
lake env lean -j1 scripts/Audit.lean
lake comparator --config=palomar/GammaTopology/comparator.json
```

After an intentional source change, rerun the source checks, rebuild the manuscript PDF, and run
`python3 checks/package.py` to regenerate the archive and checksums.
