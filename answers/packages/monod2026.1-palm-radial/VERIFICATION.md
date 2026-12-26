# Verification

Exact arithmetic checks compare the rooted Gram determinants with the clade-size formula, verify weighted history sums by enumeration and check the unrooted split-coordinate bounds. Independent numerical quadrature checks the envelope masses. Seeded sampling checks cover the rooted radius and shape laws, arbitrary centers and the unrooted four-point condition.

The Lean scope is the radial envelope inequality, the density identity after acceptance and the split-coordinate bounds for pair-distance spread one. The normalizing integrals, quotient Gram determinant, full history recurrence and sampling proof are in the manuscript.

```sh
python checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
```
