# A normalized probabilistic model for principal geodesics in branching tree space

**Question** `nye2014.3` (Nye, 2014) · **Status** Partial · **Lean** 31 analytic targets verified

This package gives a proper tree-space probability model that penalizes squared residual distance to a complete principal geodesic and squared displacement of the projection from an axial location. It gives a finite global MLE on any metric spider, explicit fitted-location asymptotic variance, and nested likelihood-based rank selection on products of metric spiders. The model covers finite metric spiders and independent products.

The [paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex) contain complete mathematical arguments and prior-work attribution.

## Main results

For `k>=3` rays, known rates `lambda>gamma>0`, and candidate pair `(j,h)` with axial location `a`, the **normalized** density is

`p(x) = exp(-lambda*residual(x,j,h)^2 - gamma*(projection(x,j,h)-a)^2)/Z(a)`.

The exact normalizer is `Z(a)=sqrt(pi/gamma)+(k-2)*sqrt(pi)/(2*sqrt(lambda))*exp(-gamma*a^2)`. The profile log likelihood is strictly concave in `a`; the unique location solves a monotone scalar equation. The **global** MLE is the highest profile likelihood among the finitely many ray pairs. With `a=0` fixed, the selected ray pair is exactly the two largest radial second moments.

Under the stated model, the unordered fitted pair is eventually correct almost surely; the location estimate is strongly consistent and asymptotically normal with explicitly computed Fisher information. A deterministic moment-error/score-margin certificate gives stable line selection.

On independent products of metric spiders, an active line in each selected factor contributes an exactly computable improvement over a proper isotropic null model. Sorting factor gains solves arbitrary-rank likelihood-based coordinate-flat selection, with nested choices.

## Deliverables and reproducibility

- `docs/paper.tex`, `docs/paper.pdf`: manuscript, proofs and literature.
- `docs/SOURCES.md`, `docs/SELECTION.md`: duplicate and primary-literature audit.
- `docs/FORMAL_SCOPE.md`, `docs/VERIFICATION.md`: exact model/paper-to-Lean and verification boundary.
- `checks/model.py`: proper generative sampler, stable scalar MLE and product ranking.
- `checks/verify.py`: independent integration, SciPy optimization and model checks.
- `lean/PrincipalLikelihood/`: verified algebraic and conditional Lean proofs.
- `lean/palomar/PrincipalLikelihood/`: independent Challenge/Solution, Comparator and v0.4 metadata.
- `submission.zip`, `SHA256SUMS`, `ARCHIVE_SHA256`: reproducible Palomar handoff archive.

Run `python3 checks/verify.py` and `python3 checks/package.py --check`. Checks require SciPy. The packaging script requires PyYAML.

The pinned Lake build and axiom audit pass for all 31 targets. See `docs/FORMAL_SCOPE.md` for the analytic statements and the statistical and measure-theoretic arguments that remain outside Lean.
