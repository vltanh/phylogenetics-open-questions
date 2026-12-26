# A normalized probabilistic model for principal geodesics in branching tree space

**Question:** `nye2014.3` (Nye, 2014) · **Status:** Partial · **Formal status:** source-reviewed, uncompiled Lean draft.

This package gives a proper tree-space probability model that penalizes squared residual distance to a complete principal geodesic and Gaussian squared projection coordinate. It gives a finite global MLE on any metric spider, explicit fitted-location asymptotic variance, and nested likelihood-based rank selection on products of metric spiders. It is not a model or practical algorithm for unrestricted high-dimensional BHV space.

The [paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex) contain complete mathematical arguments and prior-work attribution.

## Main results

For `k>=3` rays, known rates `lambda>gamma>0`, and candidate pair `(j,h)` with axial location `a`, the **normalized** density is

`p(x) = exp(-lambda*residual(x,j,h)^2 - gamma*(projection(x,j,h)-a)^2)/Z(a)`.

The exact normalizer is `Z(a)=sqrt(pi/gamma)+(k-2)*sqrt(pi)/(2*sqrt(lambda))*exp(-gamma*a^2)`. The profile log likelihood is strictly concave in `a`; the unique location solves a monotone scalar equation. Enumerating ray pairs therefore computes the **global** MLE without stochastic search. With `a=0` fixed, the selected ray pair is exactly the two largest radial second moments.

Under the stated model, the unordered fitted pair is eventually correct almost surely; the location estimate is strongly consistent and asymptotically normal with explicitly computed Fisher information. A deterministic moment-error/score-margin certificate gives stable line selection.

On independent products of metric spiders, an active line in each selected factor contributes an exactly computable improvement over a proper isotropic null model. Sorting factor gains solves arbitrary-rank likelihood-based coordinate-flat selection, with nested choices.

## Deliverables and reproducibility

- `docs/paper.tex`, `docs/paper.pdf`: five-page draft, proof and literature.
- `docs/SOURCES.md`, `docs/SELECTION.md`: duplicate and primary-literature audit.
- `docs/FORMAL_SCOPE.md`, `docs/VERIFICATION.md`: exact model/paper-to-Lean and verification boundary.
- `checks/model.py`: proper generative sampler, stable scalar MLE and product ranking.
- `checks/verify.py`: independent integration, SciPy optimization and model checks.
- `lean/PrincipalLikelihood/`: algebraic and conditional source-reviewed Lean proofs.
- `lean/palomar/PrincipalLikelihood/`: independent Challenge/Solution, Comparator and v0.4 metadata.
- `submission.zip`, `SHA256SUMS`, `ARCHIVE_SHA256`: reproducible Palomar handoff archive.

Run `python3 checks/verify.py` and `python3 checks/package.py --check`. Checks require SciPy. The package requires PyYAML and JSON Schema.

**No Lean compilation, kernel proof replay, Comparator/NanoDa run, axiom audit, external Palomar submission or expert peer review has occurred.** Literal proof bodies are complete uncompiled drafts; see `docs/FORMAL_SCOPE.md` for the genuinely unformalized probabilistic steps.
