# Whitney regularity at grove boundaries in wald space

[Paper (PDF)](paper.pdf) · [TeX source](paper.tex) · [Independent numerical check](verify.py)

**Catalogue question lueg2024.5 is answered affirmatively.** Every incident pair of wald groves satisfies Whitney condition (B), for every finite taxon set. If forests in an upper grove and a lower grove approach the same lower-grove forest, every limiting secant line lies in the limiting upper tangent plane. This includes edge contraction, component separation, and combinations with arbitrary relative rates. [Original problem, Section 6, item (5)](https://doi.org/10.1112/jlms.12893)

The forest covariance for two connected taxa is the product of edge transmissions along their unique path. Translate the coordinates that are constantly zero in the upper grove. Its matrices then have the form $x=\exp(Bt)$ in log edge parameters, with tangent plane $\operatorname{diag}(x)\operatorname{im} B$. For a limiting secant $v$ at scale $\delta_n$, two linear projections yield $h,k\in\operatorname{im} B$ such that $\operatorname{diag}(x_n)(h+k/\delta_n)\to v$. The construction works for moving lower endpoints, signed scales, and arbitrary positive exponential images of real linear spaces.

## Formal correspondence

| File | Checked result |
| --- | --- |
| [LogLimits.lean](LogLimits.lean) | Logarithmic divided differences at positive coordinates and signed logarithmic scaling at vanishing coordinates. |
| [MonomialWhitney.lean](MonomialWhitney.lean) | Closedness of projected log spaces, explicit tangent approximants, and containment of the entire limiting secant line in the limiting tangent plane. |
| [GrassmannFrames.lean](GrassmannFrames.lean) | Convergent full-rank frames yield the sequential inner and outer limit properties for planes, as required by Definition 3.3.1 in the source. |
| [WaldGroves.lean](WaldGroves.lean) | Edge products, differential in log-edge parameters, tangent curves in the open grove, and Whitney (B) for incident path-product charts. |
| [ForestWhitney.lean](ForestWhitney.lean) | Unique simple paths for finite acyclic graphs with labelled vertices, the corresponding forest covariance matrix, and the full moving-secant theorem using convergent frames. |

The final declaration is `WaldWhitney.forest_whitney_b_frames`. It uses the original grove frontier condition as its explicit hypothesis that the lower grove lies in the upper closure. The source establishes that condition for incident grove topologies and identifies each embedded tangent plane with its parametrization’s differential range. The new argument is proved directly in Lean and requires no toric or semialgebraic regularity theorem. [Lueg et al., Theorems 3.1.9 and 3.2.7](https://doi.org/10.1112/jlms.12893)

## Reproduction

The package pins Lean and Mathlib v4.19.0. From this directory run

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 verify.py
~~~

The Python check requires NumPy. It calculates the ordinary weight Jacobian independently of the log-space formula and tests the latter on 80 six-taxon boundaries involving contractions, cuts and moving lower points. At scales 0.03, 0.003, 0.0003 and 0.00003 the largest observed unit-secant residuals are 0.02231418, 0.002232562, 0.0002231355 and 0.0000223122.
