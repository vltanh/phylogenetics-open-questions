# Palomar submission package

The package follows the reference directory `fischer2025-perfect.3-fixing-taxon-extremum` and contains one question only.

- Challenge: `lean/palomar/SnappBoundary/Challenge.lean`
- Solution: `lean/palomar/SnappBoundary/Solution.lean`
- Comparator: `lean/palomar/SnappBoundary/comparator.json`
- Metadata: `lean/palomar/SnappBoundary/formalization.yaml`
- Pinned toolchain: Lean/Mathlib `v4.37.0-rc1` with `lake-manifest.json`
- Manuscript: `docs/paper.pdf`, with source `docs/paper.tex`
- Archive: `submission.zip`; file digests: `MANIFEST.sha256`; archive digest: `submission.sha256`

The archive has `lean/`, `docs/`, and the other question files directly at its root.
Extract it into a fresh directory and use its `lean/` directory as the project root.
Run `python checks/package.py` to regenerate it; run `sha256sum -c SHA256SUMS`
from the question directory to check all recorded file and archive hashes.

The standalone Solution repeats the exact definitions and finite algebraic proofs, importing only Mathlib. It does not import the Challenge. Its 23 theorem statements match the Challenge exactly. Challenge holes are intentional; no holes/custom axioms are present in the proof source or Solution.

## Recorded checks

The independent exact checker passes 561 parameter configurations, reconstructs all 16 quartet probabilities by beta moment expansion, checks every marginal on at most three alleles, tests the conditional representability formula and sharp cutoff, and checks standalone-source synchronization.

## Reproduce completed formal verification

```bash
cd lean
lake build
lake env lean scripts/Audit.lean
```

The pinned build, all 23 targets, whole audit and actual con-ron/NanoDa/Lean checks passed. Run both independent kernels with `lake env lake comparator --config=../checks/integration-evidence/comparator-both.json`. The metadata and package are prepared; no external submission has been made.

The formal claim is the finite algebraic moment model. The stochastic-process construction, beta-moment integration and graph-level existence of pair witnesses remain explicitly stated background/prose bridges in the paper. The conditional boundary limit has a finite epsilon certificate in Lean. The package must not be described as a complete formalization of SNAPP or as settling consistency under misspecification.
