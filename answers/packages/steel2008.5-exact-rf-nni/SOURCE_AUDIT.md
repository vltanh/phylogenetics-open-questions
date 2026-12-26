# Source and scope for steel2008.5

Steel and Rodrigo, Equation (1), normalize on the possible observed
trees for each input taxon set. Their model treats the error
parameters as fixed during topology search, and Discussion p. 248
asks for search algorithms. For RF, the denominator in Equation (1)
depends on the restricted topology. The assumption used in their
Proposition 1 can therefore fail for this metric.
[Steel and Rodrigo, 2008](https://doi.org/10.1080/10635150802033014)

Bryant and Steel, Sections 2 and 4, derive the decomposition over
required splits and the exact RF normalizer. The NNI calculation
shares the term from keeping the central edge, and computes each
alternative from its two closed sides. The arithmetic complexity
assumes exact unit-cost operations and packed split keys.
[Bryant and Steel, 2009](https://doi.org/10.1109/TCBB.2009.32)

Akanni et al. describe SPR heuristics in L.U.St. under approximate
scores that omit the normalizers. The six-leaf reversal compares
the normalized likelihood from Equation (1) with the numerator-only
product for equal weights. It concerns one NNI move in the stated
likelihood model.
[L.U.St. Implementation](https://doi.org/10.1186/1471-2105-15-183)
