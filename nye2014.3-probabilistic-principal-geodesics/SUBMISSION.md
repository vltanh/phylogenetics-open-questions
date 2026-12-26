# Palomar submission handoff

- Source catalogue ID: `nye2014.3`
- Mathematical result status: **Partial** (complete only for finite metric spiders and independent products)
- Formal proof status: **uncompiled, source-reviewed draft**, not kernel verified
- External submission status: **not submitted**

The manuscript source, rendered PDF, mathematical source audit, exact reference implementation, original Lean development, independent Challenge and Solution, official-formatted v0.4 metadata, comparator configuration, exact toolchain/Mathlib manifest, and reproducible ZIP are in this directory.

After obtaining Lean/Mathlib dependencies, a separate verification pass should run:

```
cd lean
lake build
lake env lean scripts/Audit.lean
```

Then inspect permitted axioms and run the separately installed Lean Comparator with `palomar/PrincipalLikelihood/comparator.json`; NanoDa must be run on the actual elaborated proof terms. This is **pending**. Source synchronization alone cannot substitute for elaboration.

The `docs/FORMAL_SCOPE.md` mapping must accompany any submission. The normalizer Gaussian integrals, geometric metric identification, strict-convex calculus, iid strong law, CLT, and full rank selection are proven in the manuscript but have not been fully translated into Lean; do not claim they have.

Regenerate the archive with `python3 checks/package.py --bundle`, and verify file hashes in `SHA256SUMS` and `ARCHIVE_SHA256`. Do not edit the archived source files without rebuilding those manifests. No external account or submission is performed by this script.
