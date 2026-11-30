# Palomar submission handoff

- Source catalogue ID: `nye2014.3`
- Mathematical result status: **Partial** (complete only for finite metric spiders and independent products)
- Formal proof status: **31 analytic targets kernel checked**
- External submission status: **not submitted**

The manuscript source, rendered PDF, mathematical source audit, exact reference implementation, original Lean development, independent Challenge and Solution, official-formatted v0.4 metadata, comparator configuration, exact toolchain/Mathlib manifest, and reproducible ZIP are in this directory.

With the pinned Lean and Mathlib dependencies available, replay the build and axiom audit:

```
cd lean
lake build
lake env lean scripts/Audit.lean
```

The pinned build and axiom audit passed. Comparator passed with Lean's default kernel using a local configuration copy with NanoDa disabled. The shipped configuration enables NanoDa.

See `docs/FORMAL_SCOPE.md` for the exact scope. The Gaussian integrals, geometric metric identification, strict-convexity calculus, iid strong law, CLT and full rank selection remain outside Lean.

Regenerate the archive with `python3 checks/package.py --bundle`, and verify file hashes in `SHA256SUMS` and `ARCHIVE_SHA256`.
