# Development note: the all-k extension is closed

The first version proved the k=2 instance with exact rational matrices and
recorded an unclaimed all-k route. This revision closes that route for every
fixed finite k≥2.

| Earlier obligation | Completed proof source |
|---|---|
| Removable population-tangent expansion | `AllKExpansion.lean`: exact finite sums, value −1/2 and derivative (k−1)/3 at zero |
| Uniform Jacobian quotient | `AllKGeometry.lean`: opposite-pair contrasts, injectivity, and inverse resolving-edge coordinate |
| Strictly positive inward direction | `SmallFidelity.lean` plus `mer_inverse12_inward` and `mer_inverse14_inward` |
| Actual model derivative and open overlap | `AllKDerivatives.lean`, `LocalOverlap.lean`, and `AllKMain.lean` |

The proof fixes the base population coordinate at s=1. This is sufficient:
the inverse charts vary the population parameter and all other coordinates,
producing full-dimensional open overlaps. The coefficients needed for arbitrary
positive base s are also elementary, but are unnecessary for the stated result.

The rational k=2 matrices remain as an independent certificate, not as evidence
for an extrapolation in k. Finite diagnostic k-values in the Python checks are
also not used as a proof of the universal statement.

Remaining work is compilation and independent review, together with optional
quantitative overlap bounds, clock restrictions, and joint observations at
several word lengths. No claim about those extensions is included.
