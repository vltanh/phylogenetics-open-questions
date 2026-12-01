# A multiplicative guarantee for bounded-window local alignment

**Partial for `akutsu2000.1`.** For gapless windows evaluated by average column relative entropy, M denotes the maximum number of distinct candidate windows in one row. The randomized algorithm has an expected multiplicative guarantee of order 1/M at any fixed positive background. With at most two candidates and uniform binary background, the fraction approaches 1/(π ln 2), about 0.4592. Finding a positive constant independent of both M and the width remains open. [Original problem](https://doi.org/10.1145/332306.332311) · [Authors' journal treatment](https://www.jstage.jst.go.jp/article/ipsjdc/3/0/3_0_174/_article).

The proof converts the quadratic deviation of letter frequencies to a positive semidefinite sign problem. A Walsh matrix represents every actual window. After rounding, a pair of independent row scans recovers a feasible choice with a controlled loss. A separate deterministic algorithm for fixed alphabets guarantees 1/L, where L is the window width.

[Paper PDF](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Sources](docs/CREDITS.md)

## Reproduce

With NumPy, CVXPY and Clarabel installed, run `python3 -B checks/verify.py`. The tests covered 531 Walsh coefficient vectors, 250 squared-norm decoding inequalities and five small numerical SDP runs checked against feasible output and exhaustive information scores. The implementation compares actual candidate information by a rational product, avoiding floating-point comparison of logarithms.

`solve(strings,length,background,seed=0,rounds=32)` returns a feasible list of windows. Supply the background as positive rational values summing to one. The numerical solver and finite seeded runs illustrate the method. The approximation theorem uses a relaxation solved to the required accuracy and randomized hyperplane rounding. No numerical SDP optimality certificate is claimed for the example runs.

## Draft Lean

Thirteen targets are present and uncompiled. Eight proof obligations remain, including analytic scalar and binary bounds, Walsh orthogonality, constructive decoding and the randomized polynomial-time guarantees. The draft provides arguments for the divergence identity, the probability-profile comparison conditional on the scalar estimate, and the norm inequalities used in decoding. No Lean build, kernel replay or axiom audit was run.

| Paper | Lean targets |
| --- | --- |
| Theorem 1 | `divergence_phi`, `scalar_bounds`, `kl_bounds`, `binary_bounds` |
| Theorem 2 | `walsh_point`, `affine_coefficients`, `support_bound`, `projected_energy`, `orthogonal_row_mass`, `directional_decoder` |
| Theorem 3 | `entropy_approx`, `two_binary` |
| Theorem 4 | `column_guarantee` |

[Challenge](lean/palomar/WindowEntropy/Challenge.lean) · [Solution](lean/palomar/WindowEntropy/Solution.lean) · [Registry metadata](lean/palomar/WindowEntropy/formalization.yaml)
