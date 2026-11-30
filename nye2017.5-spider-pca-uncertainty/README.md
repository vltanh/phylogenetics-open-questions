# Principal-geodesic endpoints and uncertainty on metric spiders

**Status: Partial. Question: `nye2017.5`.** This package addresses the uncertainty question in Nye–Tang–Weyenberg–Yoshida (2017), Section 6. General BHV principal-locus inference remains open.

The result applies to every finite metric spider, arbitrary finite samples, and nonnegative weights. It includes the three-ray BHV space with one internal edge. It does not claim that fitting inside an arbitrary spider chart solves unrestricted PCA in a larger BHV space.

## Results

- **Complete PC1 certificate.** Squared loss is total radial second moment minus the scores of two selected rays, plus explicit clipping penalties. Top-two ray scores and endpoints covering positive-weight support characterize crossing optimizers. When two scores are positive, every same-ray interval is strictly worse. Shortest endpoints are exactly the ray support maxima.
- **Sharp robust topology test.** A pair is optimal throughout a moment box exactly when every excluded upper moment bound is at most both selected lower bounds. A score gap of at least twice the uniform estimation error preserves optimality.
- **Exact bootstrap failure.** Every resampled endpoint lies within the observed ray maximum. If the population endpoint is never observed exactly, any percentile or convex-hull endpoint band confined to that envelope has coverage **zero at every finite sample size**.
- **Separated branching example.** Three rays of probabilities `(1/2, 1/3, 1/6)` and conditional Uniform(0,1) radii have unique canonical pair `{0,1}`, endpoints `(1,1)`, positive score gap `1/18`, and optimal loss `1/18`.
- **Explicit conditional repair.** When a radial maximum has CDF `(t/R)^m`, the upper bound `M/q` has exact failure probability `q^m`. For conditional iid uniform radii, choose `q = alpha^(1/m)`; no observations require an unbounded upper interval.

Endpoint anchoring was already discussed by Nye (2014). Bickel–Freedman (1981) already identified the general extrema-bootstrap problem. This draft credits both: it supplies their precise connection to fitted principal-geodesic optimizers, a full optimizer characterization, and certificates, not a new universal bootstrap failure mechanism.

## Deliverables

- `docs/paper.tex`, `docs/paper.pdf`: self-contained research draft and proof correspondence.
- `lean/SpiderPCA/`: concrete distance, weighted-loss, score, endpoint, measure, and witness proof drafts.
- `lean/palomar/SpiderPCA/Challenge.lean`, `Solution.lean`: **19 literal matching targets**, independent definitions, complete standalone Solution replay.
- Pinned toolchain/manifest, comparator, official-v0.4-valid metadata, future axiom audit.
- `checks/solver.py`: exact rational weighted PC1, robust moment-box test, bootstrap endpoint support, and displayed uniform endpoint correction.
- `checks/verify.py`: independent metric/optimization/box/bootstrap/witness checks.
- `docs/SELECTION.md`, `docs/SOURCES.md`, `docs/VERIFICATION.md`: audit, attribution, and limits.
- `submission.zip`, `SHA256SUMS`, `ARCHIVE_SHA256`: reproducible submission snapshot.

## Verification status

**Lean is source-reviewed and uncompiled.** No elaboration, kernel verification, runtime axiom audit, Comparator/NanoDa execution, or external Palomar submission is claimed. The only deliberate placeholders are in Challenge.

Passed exact checks: 3,000 projection comparisons; 240 weighted global optimizations including empty/zero weights; 648 moment-box tests; all 3,125 ordered bootstrap resamples of the five-point example (13 endpoint vectors); 150 separated-witness checks. Source definition/signature checks, metadata schema validation, and dependency pins are checked separately.

The formal model uses nonnegative radius representatives rather than a quotient metric-space instance. The uniform-mixture expectation interpretation and iid derivation of the maximum CDF are explicit standard-background boundaries. The cubic witness objective and its exact equality cases are formal targets; the zero-coverage theorem itself is a measure statement. Python refinement, arithmetic cost and probability calibration for moment intervals are not formalized.

## Reproduction

```bash
python3 checks/verify.py
python3 checks/package.py --check
python3 checks/package.py --check --bundle
cd docs
latexmk -pdf paper.tex
```

Package checks require `PyYAML` and `jsonschema`; the mathematical reference checks use only the Python standard library. Future Lean execution:

```bash
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SpiderPCA/comparator.json
```

These commands are instructions for later verification, not claims that those tools were run.
