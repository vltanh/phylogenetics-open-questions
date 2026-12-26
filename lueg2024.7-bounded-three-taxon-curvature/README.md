# Bounded curvature at complete disconnection

**Question:** `lueg2024.7`, [Lueg, Garba, Nye and Huckemann (2024), Example 5.2.1 and Conjecture 5.2.2(i)](https://doi.org/10.1112/jlms.12893).

**Result:** the three-taxon example used to motivate curvature blow-up has the opposite local behavior. In the top-dimensional grove, **every tangent sectional curvature tends uniformly to `1/8`** as the covariance tends to the fully disconnected forest `I`, using the source normalization `g_P(U,V) = tr(P⁻¹UP⁻¹V)`. All curvatures are therefore positive and bounded near that point. The draft also gives the exact sharp minimum/maximum along the source's entire symmetric path, and the separated, flat metric of the two-dimensional boundary groves.

This refutes the stated three-taxon numerical conclusion and the universal reading of the conjecture. It does **not** classify larger maximal groves or settle the separate question about Alexandrov curvature at the singular SPD boundary.

## Why the blow-up cannot occur in this grove

Three pendant transmissions `(a,b,c)` give correlations `(ab,ac,bc)`. The coordinate map has Jacobian determinant `−2abc` and a smooth explicit inverse on its positive image. Thus the grove is an open subset of the three-dimensional manifold of unit-diagonal positive definite matrices. That manifold and its induced metric extend smoothly through `I`. The determinant degeneracy of pendant coordinates at disconnection is not a curvature singularity.

The paper computes the actual Gauss numerator using `P⁻¹` and `(P∘P)⁻¹`. In bivector coordinates its curvature matrix at `I` is `(1/2)I₃`, and the metric Gram matrix is `4I₃`. An entrywise error estimate makes the resulting `1/8` limit uniform over **all** planes and **all** approaches, not only equal pendant lengths.

For equal correlations `r∈[0,1)`, the sharp extrema are

\[
\kappa_-(r)=-\frac{32r^4+35r^3+25r^2+5r-1}{8(1+r)^3(1+2r^2)},
\qquad
\kappa_+(r)=\frac{(r-1)(2r^2-1)(4r^2+7r+1)}{8(1+r)^2(1+2r^2)^2}.
\]

The source's edge parameter is `r=(1−a)²`. Both extrema tend to `1/8` as `a→1`. Mixed signs do occur farther from disconnection; for example the extrema at `r=1/2` are `−113/324` and `11/324`.

## Deliverables and scope

- `docs/paper.tex`, `docs/paper.pdf`: complete proof, source audit, exact formulas and remaining questions.
- `lean/WaldCurvature/`: explicit covariance/metric definitions, matrix identities, polarization, uniform estimates, sharp symmetric formulas and boundary metric calculation.
- `lean/palomar/WaldCurvature/`: independent Challenge importing only Mathlib with copied definitions, matching Solution, comparator configuration and v0.4 metadata.
- `lean/scripts/Audit.lean`: strict standard-axiom audit prepared for execution after compilation.
- `checks/verify.py`: symbolic spectrum and an independent exact Christoffel calculation.
- `checks/source_audit.py`: byte-identical definitions, exact target signatures and source hole/axiom checks.
- `checks/REVIEW.md`: selection, proof review and verification boundaries.

**The Lean files are source-reviewed, uncompiled proof drafts.** No kernel acceptance, executed axiom-dependency audit, Comparator/NanoDa pass, or Palomar submission is claimed. The mathematical background boundary is the standard Gauss equation/affine-invariant connection and the smooth-coordinate interpretation. The new quantitative theorems are exactly the explicit formulas in the Lean statements; no curvature bound or desired conclusion is assumed.

## Reproduce

```sh
python checks/verify.py
python checks/source_audit.py
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

The independent checker requires SymPy. With the pinned Lean/Mathlib `v4.37.0-rc1`:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/WaldCurvature/comparator.json
```

The project path for a prospective Palomar submission is `lueg2024.7-bounded-three-taxon-curvature/lean`. The last four commands remain unrun for this draft. The source's authors have not been contacted and no endorsement is claimed.
