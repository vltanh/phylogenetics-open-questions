# Identifiability in the equal-cherry exceptions for filtered binary data

**Question:** [allman2010.3](../questions.tsv), following Corollary 17 of [Allman, Holder and Rhodes (2010)](https://doi.org/10.1016/j.jtbi.2009.12.001): can numerical identifiability fail when either cherry has equal pendant transition matrices?

**Result:** The extension classifies the **entire positive exceptional locus on the known five-leaf topology**, including both orientations and all positive seven-edge competitors. With pendant fidelities \(a,a,c,d,e\) and internal fidelities \(u,v\), a point is identifiable exactly when

\[
d\ne e
\quad\text{and}\quad
au(1+c^2)\ne c(1+a^2).
\]

Exchanging the cherries gives the corresponding right-equal criterion. Every double-equal point is nonidentifiable. On each exactly-one-equal stratum, one explicit equation separates the identifiable and nonidentifiable points.

Six observable ratios give a practical exact inverse when identifiable, and a complete rational-coordinate fiber over an explicitly computed open interval otherwise. Ten strict affine tests determine the entire feasible interval. Every singular point has a nonconstant interval of positive parameters with the same observation. The previous double-equal result and its five-inequality feasibility test are retained.

## Verification status

**All nineteen modules compile, and the 53-declaration selected axiom report passes.** The corrected [source snapshot df4f03c](https://github.com/vltanh/phylogenetics-open-questions/commit/df4f03c8309d706257e64fb82ad25995c7be6745) has also passed an exact-export preflight of all twelve targets: production recursive definition/statement comparison, axiom checking, Nanoda and Lean's default kernel. The active [clean CI job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46282649924/job/141408100739) has passed its build, statement check, axiom reports and exact Python tests; fresh-copy sandboxed Comparator acceptance remains pending. The preflight and clean gate are recorded separately.

The earlier double-equal package passed all nine modules, a 201-declaration namespace audit, an 18-declaration selected audit, and the fresh-copy Comparator with both Nanoda and Lean kernels in [CI run 46272691554](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46272691554/job/141376910190). That acceptance applies to the documented predecessor snapshot, not automatically to this extension. [VERIFICATION.md](checks/VERIFICATION.md) separates the evidence.

The extended import closure contains nineteen project modules, including the umbrella import, two independent definition modules, Challenge and Solution. Twelve Comparator targets retain the original five and add the single-equal probability formula, exact reconstruction, full positive fiber, singular local interval, union classification, ten-face domain and interpolation. The library and Solution have no proof placeholders or custom axioms. The twelve Challenge placeholders specify the requested proofs.

## Model and complete fiber

The known labeled topology has cherries `{1,2}` and `{4,5}` and central leaf `3`. Every fidelity lies in `(0,1)`, corresponding to positive finite continuous-time branches. The binary symmetric transition probabilities are `(1+z)/2` for equal states and `(1-z)/2` for unequal states. Lean starts from the actual three-hidden-state Markov sum, then conditions on informative patterns. Complement pooling is proved lossless.

For the left-equal stratum, use

\[
x=a^2,\quad y=de,\quad A=auc,\quad
B=auvd,\quad E=auve,\quad C=cvd,\quad F=cve.
\]

The exact domain is

\[
0<x,y<1,\quad A,B,E,C,F>0,\quad BF=EC,
\]
\[
AC<B,\quad AB<xC,\quad BF<yA,\quad yC<F,\quad yF<C.
\]

Positive square roots recover all seven fidelities, and both coordinate maps are proved inverse. The complete observed fiber consists exactly of the feasible points of an explicit rational curve. This characterization includes every positive seven-edge competitor: observable contrasts first force it into the correct equality stratum.

The chart is governed by two linear equations in the Möbius coordinates \(X=(1+x)/(1-x)\), \(Y=(1+y)/(1-y)\):

\[
h=sY-rX,\qquad \delta rX+kY=kr+\delta t.
\]

The observable determinant is \(\Delta=k+\delta s\). If it is nonzero,

\[
X=\frac{s(kr+\delta t)-kh}{r\Delta},\qquad
Y=\frac{h+rX}{s},
\]

and all coordinates follow. At zero determinant, the complete feasible set is a nonempty open interval. Ten explicit affine faces give exact lower and upper bounds; zero slopes give constant-sign tests. Lean proves the exact domain equivalence, openness, order connectedness, nonemptiness, interpolation and bound rules.

## Exact inverse program

```sh
python infer_parameters.py checks/single_equal_example.json
python infer_parameters.py checks/singular_example.json --parameter 5003/3000
```

Input is JSON with ten positive rational pair weights, keyed by `12,13,14,15,23,24,25,34,35,45`. Normalization is automatic. The program detects the equality orientation and returns:

- `unique`: exact rational fidelity squares and approximate positive square roots;
- `one_parameter_fiber`: the complete rational-coordinate formulas, exact strict parameter interval, ten slopes/intercepts and a feasible witness with its realized parameter point;
- `empty_fiber` or `outside_supported_strata` when the input fails the applicable conditions.

The `parameter_interval` object gives rational `lower` and `upper` bounds (`upper: null` means unbounded), endpoint-exclusion flags, the ten affine faces and an exact witness. The program rejects an empty bound intersection and checks a returned witness against the original nonlinear domain and observation. `--parameter` additionally evaluates any proposed scalar. This is an inverse for exact model frequencies, not an estimator for noisy data.

The independent hidden-state checker recovers 192 interior models in both orientations, checks eight single-equal singular fibers, the double-equal fiber and rejection cases. Interval membership is also checked against the nonlinear coordinate domain, including exact endpoints and empty singular data. The retained checker covers 243 double-equal interior models and all twenty informative patterns at each. These executable checks supplement the universal proofs.

## Paper and source map

- [Draft paper source](docs/paper.tex) and [PDF](docs/paper.pdf). The PDF is regenerated and visually checked for each accepted revision.
- `lean/FilteredBinary/Defs.lean`, `Model.lean`, `Fiber.lean`, `Domain.lean`: retained double-equal model and proofs.
- `GenericSymmetry.lean`: actual generic probabilities, complement pooling, observable contrasts and stratum preservation.
- `GenericReflection.lean`: stochastic cherry exchange and observation equivariance.
- `SingleDefs.lean`, `SingleModel.lean`: seven product coordinates, exact domain, positive inverse and actual probability formulas.
- `SingleFiber.lean`: observable equations, complete coordinate fiber, rational recovery and determinant factorization.
- `SingleDomain.lean`: exact ten affine faces, global open interval, interpolation and strict bound rules.
- `SingleInterval.lean`, `SingleMain.lean`, `SingleReflection.lean`: nonconstant singular families, unrestricted competitors and complete exceptional-union classification.
- `lean/palomar/FilteredBinary/`: independent Challenge, matching Solution, Comparator configuration and registry metadata.
- [Research status](RESEARCH_STATUS.md): completed scope and explicitly deferred strengthening.

## Reproduce

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python scripts/package.py --check
bash scripts/compare_clean.sh
cd ..
python checks/verify.py
python checks/test_inference.py
cd docs
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

The comparator helper creates a fresh temporary copy excluding `.lake`, selects the pinned Lean binary, uses the normal comparator sandbox, and removes only its temporary copy. It requires Bubblewrap and access to pinned dependencies. Running it after `lake build` preserves the clean-build guarantee.

Lean and Mathlib are pinned to `v4.37.0-rc1`. Challenge definitions are copied independently from `Defs.lean` and `SingleDefs.lean` into separate modules, preserving Lean’s elaboration boundaries; theorem statements are generated together with the Solution. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

## Scope and literature

The new classification assumes the exceptional union \(a=b\) or \(d=e\). Corollary 17 of the original paper covers the both-unequal complement; that historical result is cited background and has not been re-formalized here. The extension settles the existence question and classifies the named positive finite continuous-time exceptional locus. The original article also allows non-diagonal-dominant discrete-time matrices; their negative-fidelity extension remains outside this classification, as does a separately imposed rooted-clock submodel. Unknown topology, boundary or nonpositive fidelities, and sampling-error performance remain outside the claims.

A search of the accessible original paper and subsequent literature did not locate a resolution of the stated exception. This is a literature check, not a guarantee of publication priority. The mathematical draft, formalization and checks were produced with AI assistance and have not received external mathematical or peer review.
