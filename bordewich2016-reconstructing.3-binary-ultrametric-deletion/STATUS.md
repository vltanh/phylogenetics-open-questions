# Result status

**Claimed — hardness answer to `bordewich2016-reconstructing.3`.**

The exact Vertex Cover reduction applies to the original ultrametric tree-child network model, including the requirement that the full input be unrealizable. It uses singleton sets, strict integer metrics of aspect ratio at most `5/4`, and positive rooted binary tree witnesses. The result also preserves the minimum-deletion optimum and approximation factors.

**Already answered in literature:** the unrestricted ultrametric-outlier deletion problem is NP-hard by Sidiropoulos and Wang (2015), and Sidiropoulos, Wang and Wang (2017). Their paired-point proof is explicitly credited and adapted. The positive binary witness and exact network-distance-set transfer are the refinement claimed here. The 2006 galled-network submatrix theorem uses existential path matching rather than equality of entire distance sets.

**Formal status:** source-reviewed Lean draft, uncompiled. Executable finite Python checks and package integrity checks are separate from Lean kernel verification. No external Palomar submission has occurred.

**Scope left open:** arbitrary multi-valued distance-set characterization, general exact algorithms beyond exponential search, and optimal approximation/parameterized algorithms. No assertion of NP membership for arbitrary real-valued set input is made.
