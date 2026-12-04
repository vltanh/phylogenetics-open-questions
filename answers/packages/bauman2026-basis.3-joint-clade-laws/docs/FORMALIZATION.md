# Lean draft

The Palomar project pins Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Lake manifest pins the transitive dependencies.

| Target | Paper statement |
| --- | --- |
| `exact_pgf` | Uniform ordered root split and exact multivariate PGF |
| `riccati_coefficient` | Coefficients of the Riccati equation for the clade PGF |
| `pole_exists` | The unique simple analytic zero of the linear ODE solution |
| `uniform_pole_estimate` | Exponentially accurate log ratio to the leading pole |
| `exact_cumulant` | Mixed derivative equality above the sum of the marked sizes |
| `full_lattice_differences` | Rotation witnesses for each lattice coordinate |
| `positive_covariance` | Positive definiteness of the Hessian at zero |
| `uniform_local_limit` | Uniform joint local central limit theorem with its rate |
| `local_saddlepoint` | Relative point-probability error near the mean |

The Lean tree records ordered daughters. Histories retain list multiplicity, giving the Yule law after normalization by `(n - 1)!`. Marks are distinct integers of at least two. Repeated entries in the list of differentiation axes count repeated instances of the corresponding mark in the exact cumulant threshold. The draft defines the analytic kernel by the same linear coefficient recursion as the paper. The local estimates use Euclidean gradients and Hessians via coordinate derivatives. All norms defining finite-dimensional neighborhoods can be changed to equivalent norms.

Each of the nine theorem bodies contains one explicit `sorry`. Definitions contain no placeholders or added axioms. Lean and Comparator execution were deferred. The paper gives the finite integer recurrence and the lattice projection to scalar scores as consequences.
