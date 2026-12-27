# Star mixtures: sharp moment tests and invisible marginal obstructions

**Question:** `matsen2008.2` (Matsen–Mossel–Steel, 2008, conclusion p. 1138).

**Catalogue scope:** partial; the unrestricted full H-description remains open.

**Proof status** — Lean build and axiom audit passed. The Palomar Comparator
accepted all 16 Challenge/Solution targets with Lean and NanoDa.

## Results

1. **Every n ≥ 4:** the exact projection of the closed CFN star-mixture polytope onto averaged pair/fourth Fourier coordinates has an explicit O(n)-size H-description. Feasible points have constructive certificates with at most three active-set cardinalities, `{0,m,m+1}`. The rational reference algorithm separates or reconstructs in O(n) arithmetic operations.
2. **Every n ≥ 6:** an explicit strictly positive normalized site-pattern law passes the full star-mixture test on **every proper marginal** while the full law fails it. Thus bounded-size marginal star tests cannot characterize the full polytope. The Lean proof uses uniform Walsh orthogonality, probability normalization, exact Fourier moments, finite probability marginals and the full endpoint-star construction.
3. **Five taxa:** a strictly positive rational example already passes every quartet marginal and fails globally.
4. **Robust certificate:** the global separating inequality remains valid under an explicit certified perturbation bound.

The model is the **closed polytope**, including edge fidelities 0 and 1. Strict positivity of observed site-pattern probabilities is distinct from requiring finite positive branch lengths in every mixture component. No such latter restriction is claimed.

## Exact characterization

Let `X = n(n−1)x`, `Y = n(n−1)(n−2)(n−3)y`, with `x,y` the averaged pair and fourth Fourier coordinates. Membership in the two-coordinate projection is exactly

- `0 ≤ X ≤ n(n−1)` and `0 ≤ Y ≤ (n−2)(n−3)X`;
- `Y ≥ 2(m−1)(m−2)X − m(m−1)(m−2)(m+1)` for `3 ≤ m < n`.

For a complete Fourier profile with pair coordinate `x` and every nonempty higher even coordinate zero, **full star membership** is exactly `0 ≤ n(n−1)x ≤ 6`. A constructive realization uses a uniform active triple plus the independent endpoint.

For `n ≥ 6`, take `x = 6/((n−1)(n−2))`. The full law is

`p(z) = 2^(−n) [1 − nx/2 + (x/2)(sum_i z_i)^2]`, for signs `z_i ∈ {−1,1}`.

It is strictly positive, normalized, all proper marginals are star mixtures, and the full law is not. For `n = 5`, use `x = 2/5`.

## Files and validation

- `docs/paper.tex`, `docs/paper.pdf`: manuscript and rendered draft.
- `lean/StarMoments/Defs.lean`: theorem-free canonical definitions.
- `Polygon.lean`: uniform H-description and constructive inverse.
- `Obstructions.lean`: reduced flat threshold, scalar positivity, perturbation and exact five-taxon checks.
- `Walsh.lean`: arbitrary-n orthogonality, actual density normalization, full Fourier profile and finite probability marginals.
- `FullStar.lean`: both directions of the full-model/cardinality-projection equivalence, uniform triple construction, full threshold and all-proper-marginal obstruction.
- `lean/palomar/StarMoments/`: Challenge, Solution, Comparator configuration and v0.4 metadata.
- `checks/star_moments.py`: exact rational separation/reconstruction implementation.
- `checks/verify.py`: independent exact checks.
- `checks/VERIFICATION.md`: verification record and formal scope.

Run the checks with `python checks/verify.py`. Example:

```sh
python checks/star_moments.py 5 2/5 0
python checks/star_moments.py 5 3/5 1/5
```

The first returns a negative residual and an exact separating inequality; the second returns the uniform active-four-set vertex. Inputs are rational strings. This algorithm tests a projection; for arbitrary complete profiles with six or more taxa, passing the moment test is not sufficient for full membership.

Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/` to
reproduce the build and target axiom audit. The manuscript includes a theorem-to-Lean
table and credits the existing vertex and Fourier representations to the 2008 paper.

## Submission archive

[`submission.zip`](submission.zip) contains the manuscript PDF and source, the
pinned Lean project, Palomar Challenge/Solution/configuration/metadata, checks,
license and per-file SHA-256 manifest. Its checksum is in
[`submission.sha256`](submission.sha256).
