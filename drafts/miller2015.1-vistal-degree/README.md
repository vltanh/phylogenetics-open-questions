# Exponential degree of vistal boundaries

**Result status: Claimed.** This research draft claims a full affirmative resolution of catalogue question **miller2015.1**. Lean has not been compiled. The mathematical argument and proof sources have been reviewed by AI agents; no human endorsement or kernel verification is claimed.

For every dimension `d ≥ 3`, the paper constructs a finite CAT(0) complex with exactly `d` maximal unit cubes and a fixed rational source. A genuine boundary between two geodesic itineraries has an irreducible algebraic closure of degree at least `2^(d−2)`, with exactly that degree in the height coordinate. The construction extends the original authors' degree-four example to all dimensions.

The geometric boundary is an explicit nested-radical graph. A capped radial fold and its piecewise inverse give the actual corridor metric and a path inside every unit cube. The irreducibility argument uses a concrete rational-function/AdjoinRoot tower: translating a trace-zero primitive element by one and squaring preserves its field, and the next fresh-variable square root doubles the degree. The proof does not infer a component degree merely from a large equation obtained by squaring.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Status and original-target comparison](STATUS.md).
- [Exact statement map](docs/STATEMENT_MAP.md) and [verification record](docs/VERIFICATION.md).
- [Primary-source and novelty audit](docs/SOURCE_AUDIT.md), plus the [research checkpoint](docs/RESEARCH.md).
- Seven proof modules under `lean/VistalDegree/`, with the precise source boundary documented.
- Independent Palomar `Challenge.lean` and `Solution.lean`, v0.4 metadata, and a deterministic `palomar-submission.zip` archive with SHA-256 manifest.

The formal sources prove the new fold calculations and complete reverse-fold box reconstruction, the crossing/minimization criteria, the concrete cube-face maps, and the actual field-degree induction. General quotient path metrics, CAT(0) convex gluing, and analytic-germ interpretation of the irreducible algebraic hypersurface are cited mathematical foundations, rather than fabricated Lean instances. The statement map explicitly distinguishes the combined certificate from a fully formalized CAT(0) library theorem.

## Checks

From this directory:

```sh
PYTHONDONTWRITEBYTECODE=1 python checks/generate_submission.py --check
PYTHONDONTWRITEBYTECODE=1 python checks/check_metadata.py
PYTHONDONTWRITEBYTECODE=1 python checks/verify.py
PYTHONDONTWRITEBYTECODE=1 python checks/build_submission.py
```

These run source/metadata/replay checks and exact symbolic calculations, and rebuild the archive. They do not run Lean, Lake, a kernel, Comparator, or NanoDa. The main field-degree result is proved for arbitrary depth; finite symbolic examples are regression checks only. The archive is ready for submission review; no external Palomar submission has been made.

Original question: Miller, Owen and Provan (2015), Example 3.2, [DOI](https://doi.org/10.1016/j.aam.2015.04.002), [author manuscript](https://arxiv.org/pdf/1211.7046).
