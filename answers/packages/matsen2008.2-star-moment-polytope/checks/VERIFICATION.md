# Verification record

## Model and claims

The [manuscript](../docs/paper.pdf) starts from the conditional branch probabilities with a uniform root. Its endpoint reduction uses the [CFN model of Matsen, Mossel and Steel](https://doi.org/10.1007/s11538-007-9293-y). The closed fidelities include copying and complete randomization. Strict positivity in the lower bound and marginal examples describes the site law.

The elimination argument distinguishes odd coordinates of an auxiliary subset sum from the observed odd Fourier entries, which vanish. Support minimality concerns nonnegative normalized balanced rows. Facet tests are compared on the affine space of unit mass and zero odd coordinates. The exact minima for midpoint-closed rejection sets apply on this affine space and on strictly positive symmetric laws. On strictly positive laws the minimum counts arbitrary affine halfspaces in the original probabilities. A symmetry promise supplies the odd-coordinate equations. With only unit mass given, the inequalities enforcing symmetry enter the minimum.

The marginal obstruction is a statement about ordinary probability marginals along arbitrary injections. The small projected tests use averages, so an arbitrary full input still requires a full membership test.

## Lean and manuscript

The [local instructions](../SUBMISSION.md) reproduce the pinned build, declaration audit and comparison. Lean, NanoDa and Con-Ron in verified mode accept the Solution exports. The audit restricts the proof library to `propext`, `Classical.choice` and `Quot.sound`. The statement placeholders are confined to the independent Challenge. The Solution imports the proof library.

The [map](../docs/FORMALIZATION.md) identifies the proof module for each target. The route checker compares the numbered results cited inside each proof with the dependencies extracted from the proof terms, grouping declarations by manuscript label. The PDF check compares the source and rendered digests and checks the text for unresolved references.

## Executable checks

Run `python3 -B checks/verify.py` from the package directory. It calls [verify_full.py](verify_full.py) and [verify_layers.py](verify_layers.py) and checks the projection, reconstruction, degree-two densities and marginal examples in exact arithmetic.

* Through five leaves, compare the adjacency generator with direct pairing and support minimization of normalized rational rows. Reverse the odd-column order and compare final normals. For each normal check the endpoint slacks and the rank of the tight endpoints by integer elimination. Perturb a signed endpoint mixture to test each nonempty facet in isolation.
* Compare the [quintet representatives](quintet_orbits.tsv) to the printed table and expand by all leaf permutations. Verify orbit sizes, disjointness and equality with the generated family.
* Evaluate the conditional branch product directly on sign patterns. Test the Fourier transform and reconstruct the profile from the returned mixture weights. Include endpoint patterns and failures of normalization and symmetry.
* Enumerate the graph witnesses for `(k,m) = (2,1)`, `(2,2)` and `(2,3)`. Compute their signed site tables, count strictly positive cases, check the edge obstruction and construct a nonnegative endpoint mixture for each distinct pair's midpoint by replacing a triangle.
* For leaf counts from 3 through 128, maximize the packing exponent over all admissible integer pairs and check the rounded formula. From 6 onward, check the positive-input bound as well.
* Match the omitted normals to endpoint evaluations at nonconstant sign patterns. Check equal masses and opposite slacks for the midpoint construction. Test every retained normal on a strictly positive table designed to violate only that test. Perturb the uniform law with odd characters to isolate each symmetry inequality.
* Construct the signed monomial expansions of the recursive layers and evaluate them by subset summation. Check positivity, odd balance, the zero at the full marked set and the unique allowed deletion. Enumerate the final choices in small cases and check the central binomial bound.
* Generate the scalar weights by solving the odd equations in pairs with rational arithmetic. Check the signs and vanishing conditions independently of the power series. Evaluate fixed-core rows by direct binomial formulas and subset transforms, then check the support and every odd equation.
* Test the projected inequalities at cardinality vertices, reconstruct rational convex combinations, check small normalized grids, sum raw sign tables and test the explicit marginal witnesses.

The Python programs and the quintet enumeration provide finite checks. The uniform Lean theorems concern the mathematical definitions in the [proof map](../docs/FORMALIZATION.md). The programs' arithmetic costs and memory use are outside their scope.
