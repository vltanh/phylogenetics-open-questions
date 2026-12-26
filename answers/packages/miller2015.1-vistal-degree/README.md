# Exponential degree of vistal boundaries

**Result status: Claimed.** This research draft claims a full affirmative resolution of catalogue question **miller2015.1**. The pinned Lean build and compiled axiom audit passed for all 71 certificates. The manuscript supplies the CAT(0) gluing, quotient path metric, and analytic interpretation used to connect those certificates to the original question.

For every dimension `d ≥ 3`, the paper constructs a finite CAT(0) complex with exactly `d` maximal unit cubes and a fixed rational source. A genuine boundary between two geodesic itineraries has an irreducible algebraic closure of degree at least `2^(d−2)`, with exactly that degree in the height coordinate. The construction extends the original authors' degree-four example to all dimensions.

The geometric boundary is an explicit nested-radical graph. A capped radial fold and its piecewise inverse give the actual corridor metric and a path inside every unit cube. The irreducibility argument uses a concrete rational-function/AdjoinRoot tower: translating a trace-zero primitive element by one and squaring preserves its field, and the next fresh-variable square root doubles the degree. The proof does not infer a component degree merely from a large equation obtained by squaring.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Status and original-target comparison](STATUS.md).
- [Exact statement map](docs/STATEMENT_MAP.md) and [verification record](docs/VERIFICATION.md).
- [Primary-source and novelty audit](docs/SOURCE_AUDIT.md), plus the [research checkpoint](docs/RESEARCH.md).
- Seven proof modules under `lean/VistalDegree/`, with the precise source boundary documented.
- Independent Palomar `Challenge.lean` and `Solution.lean`, v0.4 metadata, and a deterministic `palomar-submission.zip` archive with SHA-256 manifest.

The formal sources prove the new fold calculations and complete reverse-fold box reconstruction, the crossing/minimization criteria, the concrete cube-face maps, and the actual field-degree induction. The statement map links each formal certificate to its role in the manuscript proof. The manuscript gives the geometric and analytic assembly using standard quotient path metrics, CAT(0) convex gluing, and the analytic-germ interpretation of the irreducible hypersurface.

## Checks

From this directory:

```sh
PYTHONDONTWRITEBYTECODE=1 python checks/generate_submission.py --check
PYTHONDONTWRITEBYTECODE=1 python checks/check_metadata.py
PYTHONDONTWRITEBYTECODE=1 python checks/verify.py
PYTHONDONTWRITEBYTECODE=1 python checks/build_submission.py
(cd lean && lake build VistalDegree Palomar)
```

The Python checks validate source replay and metadata, run the exact arithmetic regressions, and rebuild the archive. The final command compiles both libraries using the pinned toolchain and lockfile. The field-degree proof applies at arbitrary depth. The verification record covers the compiled axiom audit and sandboxed Comparator replay of all 71 targets.

Original question: Miller, Owen and Provan (2015), Example 3.2, [DOI](https://doi.org/10.1016/j.aam.2015.04.002), [author manuscript](https://arxiv.org/pdf/1211.7046).
