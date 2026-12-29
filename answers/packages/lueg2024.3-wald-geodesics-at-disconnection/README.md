# Three-taxon wald geodesics avoid complete disconnection

[Paper (PDF)](paper.pdf) · [TeX source](paper.tex) · [Independent numerical check](verify.py)

**Partial answer to catalogue question lueg2024.3.** With three taxa, a nonconstant minimizing geodesic for the intrinsic affine-invariant wald metric can visit the fully disconnected forest only at an endpoint. The result holds on every grove and includes disconnected forests, labelled internal vertices and changes of grove. The two-taxon space is an interval. The unrestricted question remains open here for four or more taxa. [Lueg, Garba, Nye and Huckemann, Section 6(3)](https://doi.org/10.1112/jlms.12893)

If the three correlations form a vector $x$ of length $r\le 1/2$, the chord to $(r/3,r/3,r/3)$ stays inside the forest covariance model and has Euclidean length at most $\sqrt{2/3}\,r$. A single surviving pair attains this bound. Two such chords give a shorter connection than a route through complete disconnection when $r\le1/100$. The proof uses the eigenvalues and affine-invariant metric tensor of the actual covariance matrices.

For any number of taxa, the same shortcut rules out an interior visit when both branches have ultrametric forests at arbitrarily small common positive radii. The forests on the two branches can have different hierarchies. On a four-taxon star with unequal pendant transmissions proportional to $1,2,3,4$, the chord towards an equicorrelated forest immediately violates the four-point condition. This identifies a concrete limit of the common-centre argument.

## Formal correspondence

| Module | Checked content |
| --- | --- |
| [ThreeTaxa.lean](ThreeTaxa.lean) | Three-label four-point inequalities, chord admissibility, sharp Euclidean contraction factor and an extremizing forest. |
| [WaldCorner.lean](WaldCorner.lean) | Strict shortening and exclusion of an interior visit by any constant-speed geodesic satisfying the two local metric bounds. |
| [InformationGeometry.lean](InformationGeometry.lean) | Actual three-taxon covariance eigenvalues, ambient spectral-distance lower bound, information speed upper bound, and the theorem `three_taxon_intrinsic`. |
| [InformationTensor.lean](InformationTensor.lean) | `tensor_formula` identifies the squared-speed expression with the original matrix trace formula under nonsingularity. |
| [UltrametricCorners.lean](UltrametricCorners.lean) | Ultrametricity implies the multiplicative four-point condition, is preserved along these chords, and gives the finite-dimensional Euclidean bound. The four-taxon obstruction is also checked. |

The formal metric interface `IntrinsicDistance` specifies symmetry, triangle inequality, the lower bound by the published unrestricted SPD distance from the identity, and the upper bound by any uniform speed bound along an admissible unit-interval chord. These properties follow from the definition of intrinsic length. The published characterization of the wald image and these length-space facts connect the Lean theorem to the original geodesics. The many-taxon proposition combines the checked admissibility and Euclidean estimates with the general-dimensional spectral comparison proved in the paper. [Source, Sections 1.3, 3.1 and 4.1](https://doi.org/10.1112/jlms.12893)

## Reproduction

The package pins Lean and Mathlib v4.19.0. From this directory run

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 verify.py
~~~

The Python check requires NumPy. It integrates the proposed chord lengths using the original matrix trace tensor, compares them with the sum of the two ambient radial distances, and tests all four-point conditions along the chords on 192 pairs of forests. It includes boundary chains, isolated taxa and ultrametric forests with different hierarchies, and checks the four-taxon obstruction separately.
