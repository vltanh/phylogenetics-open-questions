# A compact link for wald space

[Paper (PDF)](paper.pdf) · [TeX source](paper.tex) · [Independent forest checks](verify.py)

**Catalogue question lueg2024.4 is answered affirmatively.** For every finite taxon set of size at least two and every $0<a<1$, the forests whose largest pairwise correlation is $a$ form a compact, nonempty space $K_a$. The whole wald space is homeomorphic to $([0,1)\times K_a)/(\{0\}\times K_a)$. The fully disconnected forest is the vertex, and positive radial motion multiplies all finite edge lengths by a common factor. Each closed height range $[0,b]$ for $b<1$ gives a compact truncated cone. The whole space has an open upper end. One taxon gives a single point. [Original problem, Section 6(4) and Remark 3.1.6(4)](https://doi.org/10.1112/jlms.12893)

The original product-level slices are also compact and each is homeomorphic to the link. The affine outward extension suggested in the source fails for a labelled three-vertex path with edge transmissions $1/2$. Its end-to-end correlation $1/4$ must be at least the product of its other two correlations. Multiplying every off-diagonal entry by $t>1$ violates that inequality. The cone theorem uses positive entrywise powers and concerns the topology induced by the information metric.

## Formal correspondence

| Module | Checked content |
| --- | --- |
| [PowerCone.lean](PowerCone.lean) | The explicit homeomorphism for any finite nonnegative coordinate model closed under positive powers, including continuity at the vertex. |
| [ConeQuotient.lean](ConeQuotient.lean) | The collapse map has the stated fibres and induces the quotient topology for a compact nonempty link. |
| [ForestCone.lean](ForestCone.lean) | The finite wald covariance model, compact links, path products under length scaling, the one-taxon case, coordinate homeomorphism, and three-taxon affine counterexample. |
| [ProductSlices.lean](ProductSlices.lean) | Strict monotonicity, endpoint limits and unique intersection with the proposed product levels. |
| [OriginalSections.lean](OriginalSections.lean) | Compactness of product sections and their homeomorphism to any positive maximum-correlation section. |

The Lean domain is the covariance model defined by all multiplicative four-point inequalities with repeated labels allowed, symmetry, unit covariance diagonal, and off-diagonal entries in $[0,1)$. The paper identifies this with weighted forests using Buneman's published tree-metric theorem and explains positive definiteness. The primary declarations are `wald_homeomorph`, `forest_cone_quotient` and `sectionHomeomorph` in namespace `WaldCone`.

## Reproduction

The package pins Lean and Mathlib v4.19.0. From this directory run

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 verify.py
~~~

The Python check uses the standard library. It computes path products directly on randomly generated labelled forests, tests the four-point conditions, and checks three levels of both kinds of section on 196 non-apex forests on two through nine taxa. It also checks the affine counterexample against the four-point criterion.
