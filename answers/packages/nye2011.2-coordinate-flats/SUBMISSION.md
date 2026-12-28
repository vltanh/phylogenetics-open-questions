# Palomar handoff: nested coordinate-flat PCA

**Question:** `nye2011.2` — **Research result:** Partial — **Formal status:** source-reviewed uncompiled proof draft.

The self-contained `submission.zip` includes the paper, source, exact reference solver and checks, pinned Lean project, independent Challenge/Solution and comparator configuration. Metadata follow the `formalization.yaml` v0.4 convention. The package mirrors the organizational intent of `fischer2025-perfect.3-fixing-taxon-extremum`.

Reproduce from this directory:

```sh
python3 checks/verify.py
python3 checks/package.py --check
python3 checks/package.py --bundle
cd lean
lake build
lake env lean palomar/CoordinateFlats/Solution.lean
```

The last two commands are future work; they were **not run**. Perform the kernel build, axiom audit, Comparator/NanoDa test, independent novelty review, and external submission before calling the package verified or accepted. The source expressly limits the claims to coordinate-aligned Euclidean product flats.
