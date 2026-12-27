# Exact PCA and discriminant segments in polyhedral tree spaces

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.

Lean treats chain realization as an interface and verifies distance, projection and score formulas. Effective quantifier elimination, product-geodesic geometry and derivative exclusion are paper inputs. The global algorithm is an existence result for explicitly listed algebraic polyhedral data. The finite positive unattained case requires reporting the supremum separately from any maximizing segment.

**Status: Partial. `feragen2013.3`.** The paper addresses exact global algorithm existence for the source PCA and strict LDA objectives, including the original vector-valued anatomical tree-space, for finite algebraic inputs. Practical large-scale global computation and the broader request for better statistical definitions remain open.

## Results

The defining objective is the squared difference of the projected class means divided by the **sum of unnormalized within-class scatters**, as in [Feragen et al., equation (5)](https://doi.org/10.1007/978-3-642-38868-2_7).

- **Exact continuous endpoint optimization:** after rational projection coordinates on a carrier geodesic are supplied, optimize every subsegment through finitely many convex quadratic programs in three variables. Singular programs and coincident observations are included.
- **Global exact PCA/LDA in the original model:** represent every geodesic by a bounded number of straight pieces through the finite polyhedral cells. Polynomial formulas describe true distances and true metric projections. Classical real quantifier elimination returns PCA minimizers and classifies LDA as empty, unbounded, finitely attained, or finitely unattained. It computes algebraic suprema and algebraic endpoint witnesses, with no LDA endpoint bound.
- **An explicit complexity bound:** real cell selectors avoid enumerating all itineraries. For rational input the formula has polynomial size, degree at most three and at most three quantifier blocks. Established fixed-block elimination gives a `2^(L^O(1))` bit upper bound in the explicitly listed input length. The number of tree-space cells can already be enormous. This is an exact existence algorithm, not a practical runtime claim.
- **A finite supremum need not be attained:** rational samples in `R_+^d × Spider₃`, with `60d` observations in each class, have strict Fisher supremum `1/(105d)` and no maximizing segment. Explicit rational segments score `16/(1680d + 1080ε²)` and approach the bound as `ε→0`. With `d=4`, the counterexample is global in the full four-taxon scalar BHV space including pendant coordinates.
- **Global algorithm on any real tree:** all informative segments are covered by observed-point carriers. For arbitrary sample size and arbitrary finite hull shape, the result is a rational attained maximum, an unbounded-score certificate, or an empty strict-ratio domain. At most `O(M⁴)` constant-size QPs are needed; prefix moments and binary searches use `O(M⁴ log M)` other arithmetic operations.
- **Sharp characterization:** distinct zero-scatter class projections exist exactly when the two class hulls are disjoint. If they intersect, every defined Fisher score satisfies `J ≤ 2 − 1/m − 1/n < 2`. The bound is attained for every positive pair of class sizes with `m+n>2`.
- **Observed endpoints can be suboptimal:** for `A=(4,8,9)` and `B=(2,5,8)`, the best pair of observed coordinates scores `1/6`, while the exact continuous optimum is `4/21`, attained at `[23/3,9]`.

A real tree is a branching one-dimensional metric space. Feragen's anatomical tree-space is a higher-dimensional space whose points are anatomical trees. The general polynomial reduction covers the latter: each compatible topology gives a coordinate linear subspace with its vector attributes. The faster rational QP solver is a special case. The nonattainment example is proved in its stated full BHV space; an embedding alone is not used to claim nonattainment in the particular twenty-leaf, fifteen-attribute application.

## Zero denominators

The original real ratio has domain `D>0`. A distinct zero-scatter projection is reported separately as a perfect-separation certificate. **On a real tree**, disjoint class hulls and a nonsingleton class give an unbounded strict ratio. If both classes have singleton support, the strict domain is empty, even when their support points differ. The general algorithm does not infer attainment or unboundedness from a zero denominator alone. No claim silently treats real division by zero as infinity.

## Deliverables

- [`docs/paper.pdf`](docs/paper.pdf) and [`docs/paper.tex`](docs/paper.tex): complete mathematical draft and explicit formal-scope table.
- [`checks/exact_lda.py`](checks/exact_lda.py): exact rational carrier/tree solver, including Gaussian elimination, Fourier–Motzkin feasibility, singular active sets and independently checked KKT certificates.
- [`checks/global_formula.py`](checks/global_formula.py): explicit global formula compiler with Redlog and Wolfram exports; [`checks/global_example.json`](checks/global_example.json) is a genuinely higher-dimensional example.
- [`lean/`](lean/): pinned Lean/Mathlib project, independent Challenge targets and a full standalone Solution replay. The exact target list is [`lean/scripts/targets.json`](lean/scripts/targets.json).
- [`docs/PROOF_MAP.md`](docs/PROOF_MAP.md): paper-to-Lean correspondence and remaining dependencies.
- [`docs/SOURCES.md`](docs/SOURCES.md) and [`docs/SELECTION.md`](docs/SELECTION.md): original-source, literature and repository audit.
- [`SUBMISSION.md`](SUBMISSION.md): Palomar project paths and remaining execution gates.

## Verification

Lean covers scalar and quadratic program certificates, distance and projection formulas, polynomial score equations, compact reduction and supremum classification. Cell itineraries, full-space geometry, quantifier elimination and complexity depend on mathematical arguments or cited algorithms.

The exact tests check moment formulas, domain classification, endpoint improvement and rejection of corrupted KKT certificates. The formula tests cover chain constraints, variable freshness, degree and quantifier structure. The exporter produces input for external quantifier elimination. These tests do not run a quantifier elimination engine.

```sh
python checks/verify.py
python checks/verify_global_formula.py
python checks/nonattainment.py
python lean/scripts/sync_palomar.py --check
python checks/validate_package.py
```

Generate an external exact-backend input, without running that backend:

```sh
python checks/global_formula.py checks/global_example.json --format redlog --output /tmp/segment-lda.red
python checks/global_formula.py checks/global_example.json --objective pca --format wolfram --output /tmp/segment-pca.wl
```

`--free-endpoints` retains endpoint coordinates for algebraic witness extraction after the optimum or target threshold is determined. The input complex must satisfy the CAT(0) hypothesis; the compiler checks rational input shape and data membership, not a general curvature-recognition theorem.

Local proof checks

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SegmentLDA/comparator.json
```

## Prior work and novelty

Feragen and coauthors describe data piling and cite Ahn and Marron (2010). Lin, Sturmfels, Tang and Yoshida apply quantifier elimination to tree-space convexity. The manuscript uses those ideas for global PCA and strict-domain LDA and gives a finite nonattainment example.

## License

[Apache-2.0](LICENSE)
