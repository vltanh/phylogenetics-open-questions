# Exact continuous-endpoint discriminant segments

**Status: Partial — `feragen2013.3`.** This addresses the LDA component of Feragen et al.'s 2013 question about exact tree-space statistics. General PCA/LDA optimization over unrestricted geodesics in their higher-dimensional anatomical tree-space remains open.

## Results

The defining objective is the squared difference of the projected class means divided by the **sum of unnormalized within-class scatters**, as in [Feragen et al., equation (5)](https://doi.org/10.1007/978-3-642-38868-2_7).

- **Exact continuous endpoint optimization:** after rational projection coordinates on a carrier geodesic are supplied, optimize every subsegment through finitely many convex quadratic programs in three variables. Singular programs and coincident observations are included.
- **Global algorithm on any real tree:** all informative segments are covered by observed-point carriers. For arbitrary sample size and arbitrary finite hull shape, the result is a rational attained maximum, an unbounded-score certificate, or an empty strict-ratio domain. At most `O(M⁴)` constant-size QPs are needed; prefix moments and binary searches use `O(M⁴ log M)` other arithmetic operations.
- **Sharp characterization:** distinct zero-scatter class projections exist exactly when the two class hulls are disjoint. If they intersect, every defined Fisher score satisfies `J ≤ 2 − 1/m − 1/n < 2`. The bound is attained for every positive pair of class sizes with `m+n>2`.
- **Observed endpoints can be suboptimal:** for `A=(4,8,9)` and `B=(2,5,8)`, the best pair of observed coordinates scores `1/6`, while the exact continuous optimum is `4/21`, attained at `[23/3,9]`.

A real tree is a branching one-dimensional metric space. Feragen's anatomical tree-space is a higher-dimensional space whose points are anatomical trees. The global result applies to the former. The carrier refinement applies to the latter once its projection coordinates are supplied exactly; those coordinates need not be rational in general.

## Zero denominators

The original real ratio has domain `D>0`. A distinct zero-scatter projection is reported separately as a perfect-separation certificate. If class hulls are disjoint and at least one class has two distinct support points, the strict ratio is unbounded. If both classes have singleton support, its strict domain is empty, even when their support points differ. No claim silently treats real division by zero as infinity.

## Deliverables

- [`docs/paper.pdf`](docs/paper.pdf) and [`docs/paper.tex`](docs/paper.tex): complete mathematical draft and explicit formal-scope table.
- [`checks/exact_lda.py`](checks/exact_lda.py): exact rational carrier/tree solver, including Gaussian elimination, Fourier–Motzkin feasibility, singular active sets and independently checked KKT certificates.
- [`lean/`](lean/): pinned Lean/Mathlib project; **40 independent Challenge targets** and a full standalone Solution replay.
- [`docs/PROOF_MAP.md`](docs/PROOF_MAP.md): paper-to-Lean correspondence and remaining dependencies.
- [`docs/SOURCES.md`](docs/SOURCES.md) and [`docs/SELECTION.md`](docs/SELECTION.md): original-source, literature and repository audit.
- [`SUBMISSION.md`](SUBMISSION.md): Palomar project paths and remaining execution gates.

## Verification

**The Lean source was reviewed but not compiled or kernel checked.** Static source checks establish identical Challenge definitions, exactly matching target signatures, standalone proof replay and no proof holes/custom axioms in the development or Solution. They do not establish Lean elaboration or kernel acceptance.

The formal targets cover actual scalar clipping/moment identities, PSD residual quadratics, coordinate-to-functional KKT stationarity, certificate soundness, finite-cover transfer under an explicit covering contract, normalization/dehomogenization, separation identities, the sharp empirical overlap bound and exact fixture arithmetic. Real-tree carrier coverage, classical QP attainment/KKT existence, construction of the sorted covering contract, rational bit complexity, the unbounded limit and Python refinement remain explicitly identified paper arguments or dependencies. This is not a claim that the full global algorithm is already mechanized.

Exact computational regressions passed **2,454 checks**, including six finite-tree graph fixtures, direct moment comparisons, sharpness cases, finite/unbounded/empty-domain classification, the strict endpoint improvement, and rejected corrupted KKT certificates. These checks support the implementation; the finite proof gives global completeness.

```sh
python checks/verify.py
python lean/scripts/sync_palomar.py --check
python checks/validate_package.py
```

For later execution, after dependencies are available:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/SegmentLDA/comparator.json
```

No Lean build, executable axiom audit, Comparator/NanoDa run, external submission or human peer review is claimed.

## Prior work and novelty

The source already identifies data piling and cites Ahn–Marron (2010). Convex QP attainment, exact rational QP solving, KKT conditions, finite active sets, Cauchy–Schwarz and polyhedral homogenization are classical. This draft's proposed contribution is their concrete continuous-endpoint reduction and its metric-tree coverage and sharp overlap consequences. Targeted searches found no earlier treatment of this exact metric-tree problem; broader novelty review is pending.

Repository main, all remote branches, and all-state PR searches were checked. Existing work on `feragen2013.2` (PR #246), `nye2017.7` (#77), and other PCA targets was excluded. This PR adds only this question directory.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6 Astra Pro), using parallel research and independent agent review, prepared the mathematics, code, proof draft and packaging. No person has checked the draft line by line. Apache-2.0; see [LICENSE](LICENSE).
