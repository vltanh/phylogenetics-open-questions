# Exact nested PCA on products of metric spiders

**Question: `nye2011.2` — Status: Partial research result.** This is a restricted but complete construction of geodesically convex two- and higher-dimensional principal flats, centered at the product Fréchet mean. It is not a solution for unrestricted BHV tree space.

## Main results

For `X = ∏_h Spider(k_h)`, each factor's first and second ray moments determine its Fréchet center and the best full two-ray line through that center. Selecting the `s` largest per-factor improvements produces a dimension-`s` geodesically convex Euclidean flat with globally minimal projection loss **among Fréchet-centered coordinate flats**. The optimal flats may be chosen nested for all ranks. Rational computation takes `O(nm + Σ k_h + m log m)` arithmetic operations.

Under a positive population center-regime margin and bounded radii, a simultaneous high-probability excess-risk bound is proved, including the displacement of inactive estimated centers. This restriction matters: at a partly sticky population mean, an explicit three-atom distribution gives a **two-point limiting distribution (5 and 10)** of empirical centered-PC1 risk and inconsistent line selection even though the empirical Fréchet mean is consistent. A diagonal example shows that this coordinate-flat family has no uniform approximation factor for unrestricted PCA.

## Files

- `docs/paper.pdf`, `docs/paper.tex`: self-contained research manuscript with complete mathematical proofs.
- `docs/SOURCES.md`, `docs/FORMAL_SCOPE.md`: primary literature and exact unformalized bridges.
- `lean/CoordinateFlats/`: Lean proof draft for center algebra, selection, stability and rational witness.
- `lean/palomar/CoordinateFlats/`: independent Challenge and Solution, 24 matching targets, comparator configuration and metadata.
- `checks/model.py`, `checks/verify.py`: independent rational exhaustive verification of the coordinate-flat optimization, critical witness, and diagonal limit.
- `submission.zip`, `SHA256SUMS`, `ARCHIVE_SHA256`: reproducible Palomar handoff snapshot.

## Verification

The reference checker passed 1,059 exact exhaustive rank-comparisons, critical-witness perturbation tests, and diagonal examples. Source and signature replay checks were completed. Manuscript rendered and visually reviewed.

**Lean is source-reviewed and uncompiled.** The draft does not assert Lean kernel verification, a full quotient-metric instance for the product spider, formal Hoeffding/CLT integration, or external Palomar submission. These boundaries are recorded in `docs/FORMAL_SCOPE.md`.

Run `python3 checks/verify.py` and `python3 checks/package.py --check` from the root. Use `python3 checks/package.py --bundle` to refresh the deterministic submission archive.
