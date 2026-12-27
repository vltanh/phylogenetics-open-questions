# Verification

**Partial answer for `roychoudhury2015.1`.**

| Check | Scope |
| --- | --- |
| Lean and Lake | `leanprover/lean4:v4.37.0-rc1`, with Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Statement generation | The library, standalone Challenge and Solution have identical theorem headers. The shared definitions are identical. |
| Axiom audit | The library and Solution use `propext`, `Classical.choice` and `Quot.sound` as the permitted axiom set. |
| Comparator | The exported standalone Challenge statements match the Solution. NanoDa and Con-Ron in verified mode check the Solution. |
| Independent computations | Exact rational and high-precision scalar checks cover the barrier, noncommuting matrix identities, mean-coordinate bounds, Brownian clade covariance and root-augmented distances. |
| Metadata and manuscript | The v0.4 schema and alignment entries validate. The PDF builds from the TeX source. |

The Lean claims establish the empirical-loss decomposition, spectral and coordinate bounds, convergence in covariance and mean, and the finite clade-cone results. The almost-sure theorem assumes empirical moment convergence and positive definiteness. The manuscript invokes the strong law and positive-definite openness for the iid Gaussian application, and uses finite-tail reindexing for the all-index Lean hypothesis. Recovery of a particular discrete tree topology assumes exclusion of the true covariance from every competing cone.

Equation (2) and Sections 4 to 6 of RoyChoudhury, Willis and Bunge identify the model with a common mean `κ`, Brownian covariance and the product tree metric. The paper's strictly positive pendant-edge domain is open. The determinant-free comparison theorem supplies covariance, shared-mean and augmented-distance consistency in that model. Attainment in the open domain and convergence in the full product tree metric remain outside the package.
