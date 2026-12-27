# Finite-sample confidence sets for principal loci in BHV tree space

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

The concentration theorem uses bounded per-center losses and a finite grid. The spider model treats every radius-zero representative as the same point. The result gives finite-sample outer confidence regions under boundedness and certified numerical errors. It does not require uniqueness or establish bootstrap validity for unrestricted configurations.

**Status: Partial. Question: `nye2017.5`.** This package addresses the uncertainty question in Nye–Tang–Weyenberg–Yoshida (2017), Section 6. It gives confidence regions for **full BHV principal loci with bounded vertices and data, at every finite taxon count, order, and positive sample size**. For principal geodesics, bounded population support alone gives the needed cap after canonical trimming. Sharp asymptotics and general bootstrap validity remain open.

The spider chart gives exact finite examples and a counterexample to percentile bootstrap coverage. An optimum on this chart need not be a global BHV optimum.

## Results

- **Full-geometry confidence sets.** Let iid trees lie in a known ball of radius `R`, and let `q` vertices range over a ball of radius `S`. With `D = R + S`, a vertex grid of mesh `delta` and `N` configurations has a simultaneous Hoeffding event of failure probability at most `2N exp(-2n t²/D⁴)`. Locus loss changes by at most `2D delta` between a configuration and its grid representative. No fixed topology, smoothness, unique projection, or unique minimizer is assumed.
- **Finite certified region.** Compute empirical loss intervals `[lo_g, hi_g]` of width at most `eta`, let `U = min hi_g`, and retain precisely the grid cells satisfying `lo_g <= U + 2t + 2D delta`. Their union covers **every** population minimizer on the same event. Every retained configuration has excess risk at most `4t + 6D delta + 2eta`.
- **Derived cap for unrestricted PC1.** If the population support lies in the radius-`R` ball, every segment of risk at most `R²` has all support projections in the radius-`3R` ball. Trimming to their extrema preserves risk. Compact reduction therefore proves existence and makes the confidence theorem cover every canonically trimmed unrestricted population principal geodesic by taking `S = 3R`.
- **Finite numerical certificates.** A simplex mesh `tau` and spatial barycenter mesh `h` approximate the full locus within `rho = S tau + 2 sqrt(S h)`. This yields empirical loss intervals of radius `2D rho`, including their numerical error in the confidence rule. The exhaustive method can be exponential; no scalable full-BHV implementation is claimed.
- **Complete PC1 certificate.** Squared loss is total radial second moment minus the scores of two selected rays, plus explicit clipping penalties. Top-two ray scores and endpoints covering positive-weight support characterize crossing optimizers. When two scores are positive, every same-ray interval is strictly worse. Shortest endpoints are exactly the ray support maxima.
- **Sharp robust topology test.** A pair is optimal throughout a moment box exactly when every excluded upper moment bound is at most both selected lower bounds. A score gap of at least twice the uniform estimation error preserves optimality.
- **Exact bootstrap failure.** Every resampled endpoint lies within the observed ray maximum. If the population endpoint is never observed exactly, any percentile or convex-hull endpoint band confined to that envelope has coverage **zero at every finite sample size**.
- **Separated branching example.** Three rays of probabilities `(1/2, 1/3, 1/6)` and conditional Uniform(0,1) radii have unique canonical pair `{0,1}`, endpoints `(1,1)`, positive score gap `1/18`, and optimal loss `1/18`.
- **Explicit conditional repair.** When a radial maximum has CDF `(t/R)^m`, the upper bound `M/q` has exact failure probability `q^m`. For conditional iid uniform radii, choose `q = alpha^(1/m)`; no observations require an unbounded upper interval.

**Prior work is explicit.** Vogel (2008) already gives general concentration-based confidence regions for nonunique optimization solutions; Sturm (2003) supplies CAT(0) barycenter contraction and projection facts. These principles are not claimed as new. The addition is their quantitative BHV moving-locus specialization, derived PC1 cap, and finite numerical certificate. Endpoint anchoring was already discussed by Nye (2014), and Bickel–Freedman (1981) already identified extrema-bootstrap failure. See `docs/SOURCES.md` for the extended literature audit, including recent general inference work.

## Deliverables

- `docs/paper.tex`, `docs/full_geometry.tex`, `docs/paper.pdf`: self-contained research draft and proof correspondence.
- `lean/SpiderPCA/`: metric-locus, numerical, bounded-variable concentration, confidence-set, distance, weighted-loss, endpoint, and witness proofs.
- `lean/palomar/SpiderPCA/` contains the Challenge and the independent Solution replay.
- Pinned toolchain/manifest, comparator, official-v0.4-valid metadata, axiom audit.
- `checks/solver.py`: exact rational weighted PC1, robust moment-box test, bootstrap endpoint support, and displayed uniform endpoint correction.
- `checks/verify.py`: independent metric/optimization/box/bootstrap/witness checks.
- `checks/locus_confidence.py`: exact-rational confidence thresholds and cell elimination, certified finite-weight locus intervals, and a synthetic Euclidean-orthant example.
- `docs/SELECTION.md`, `docs/SOURCES.md`, `docs/VERIFICATION.md`: audit, attribution, and limits.
- `submission.zip`, `SHA256SUMS`, `ARCHIVE_SHA256`: reproducible submission snapshot.

## Verification status

Exact checks compare projections, weighted optimizers, moment boxes, bootstrap resamples and the continuous example.

The library uses ordinary metric and measure spaces. It proves the quantitative implications under explicit point-matching, variance-gap, nonexpansiveness, compact-reduction, and finite-cover hypotheses. The end-to-end concentration theorem uses Mathlib's actual Hoeffding and independence results. BHV construction, Sturm's CAT(0) theorems, explicit orthant/simplex nets, projected-support extrema, and Python refinement are stated mathematical bridges, not hidden custom Lean axioms. The spider model uses radius representatives; its uniform-mixture integral and iid maximum-CDF interpretations remain explicit background boundaries.

## Reproduction

```bash
python3 checks/verify.py
python3 checks/locus_confidence.py
python3 checks/package.py --check
python3 checks/package.py --check --bundle
cd docs
latexmk -pdf paper.tex
```

The package checks use PyYAML and jsonschema. The mathematical tests use the Python standard library. Run the proof checks from the package root.

```bash
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SpiderPCA/comparator.json
```
