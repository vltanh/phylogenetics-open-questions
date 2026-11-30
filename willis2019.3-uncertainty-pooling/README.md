# Sharp uncertainty bounds for pooling phylogenetic trees near polytomies

**Result status: Partial.** This package does not settle the full original question. General BHV meta-analysis and statistical calibration remain open. See [STATUS.md](STATUS.md).

A partial answer to **`willis2019.3`**, the 2019 proposal to incorporate differing uncertainty in estimated input trees through meta-analysis.

## Result

Fix nonnegative study weights summing to one. Each study supplies an intrinsic mean of radius `rᵢ` on a specified ray and a Fréchet variance `vᵢ`. On a spider with at least three rays, write

\[
U_j=\sum_{i\in A_j}w_i r_i-\sum_{i\notin A_j}w_i r_i,
\qquad
L_j=\sum_{i\in A_j}w_i r_i-\sum_{i\notin A_j}w_i\sqrt{r_i^2+v_i},
\]

where `Aⱼ` contains studies with a positive mean on ray `j`. Origin-centered studies count in the second sum for every ray.

There is at most one positive `Uⱼ`. If none exists, every compatible pooled law has mean at the origin. Otherwise, the **exact set of pooled means** is the segment on that unique ray with radii

\[
[\max(0,L_j),\ U_j].
\]

Every point is attained by **at most three nonzero-weight atoms per study**, independently of the number of pages. The result supplies a linear-arithmetic algorithm and constructive extremizers. Uncertainty can shorten or collapse the edge selected by pooling study means, but cannot choose a different ray. The two-page line is a separate exact-pooling case.

Further results characterize the folded first-moment vector as exactly the information needed for universal pooling, prove a sharp constant-one score-to-tree error bound, and transfer a **supplied calibrated score event** into a confidence ball. The product version permits different page counts and arbitrary dependence between observed coordinates, using per-factor variances. BHV backbones with arbitrarily many independent degree-four resolution choices give products of tripods and common-edge coordinates.

**Identification does not itself provide a confidence level.** The full Willis proposal on unrestricted BHV space remains open. Numbered actual-law results cover finite supports of arbitrary size. The extension to general finite-second-moment laws uses the same moment identities; its full measure-theoretic Lean bridge is a recorded checkpoint.

## Deliverables

- [Paper PDF](docs/paper.pdf), [LaTeX](docs/paper.tex), and [exact statement map](docs/STATEMENT_MAP.md).
- [Source and novelty audit](docs/SOURCE_AUDIT.md), [research checkpoint](docs/RESEARCH.md), and [verification record](docs/VERIFICATION.md).
- [Exact pooling algorithm and witness constructors](checks/pooling.py).
- [Prepared Palomar archive](palomar-submission.zip), including a SHA-256 manifest. Nothing has been submitted to Palomar.

The original spider mean formula, folded coordinates, and failure of replacing distributions by their barycenters are credited to existing work. The contribution is the sharp complete identified set from means and variances, its three-atom realization, and the associated information and calibration characterization. The source search was bounded; it is not an exhaustive certification of publication priority.

## Reproduce the exact checks

Dependencies: Python 3, SymPy, PyYAML, and jsonschema. No Lean executable is used by these commands.

```sh
python checks/pooling.py
python checks/verify.py
python lean/scripts/check_sources.py
python checks/build_submission.py
```

The independent checker uses exact rational and algebraic expressions. It checks 91 summary cases and 364 attained points, direct atom risks and reported variances, arbitrary finite-support inputs, the positive-variance origin boundary, a same-summary/log-covariance counterexample, the two-page exception, score stability, and six compatible split constructions up to twenty independent BHV tripods. These are construction certificates and regression checks; the arbitrary-size proofs are in the paper and Lean draft.

Rebuild the PDF with two runs of:

```sh
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
```

## Lean and Palomar

Lean and Mathlib are pinned to `v4.37.0-rc1`, following the requested Fischer reference layout. There are **27 independent exported targets**. Challenge imports only Mathlib and copies canonical definitions. Solution replays every proof module in the independent namespace, so no theorem relies on type identity with the implementation namespace. The generator and source checker verify exact definitions, theorem signatures, and full proof-source replay.

**Status: source-reviewed, uncompiled proof draft.** Lean has not been compiled. No elaboration, kernel verification, compiled axiom audit, Comparator, or NanoDa run is claimed. Implementation and Solution contain no `sorry`, `admit`, `axiom`, `unsafe`, or `native_decide`; only Challenge contains intentional target holes.

For a later machine-verification run:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/UncertaintyPooling/comparator.json
```

Project path within the archive: **`lean`**. Metadata: `lean/palomar/UncertaintyPooling/formalization.yaml`, validated against the bundled official v0.4 schema. The BHV common-edge isometry and the elementary construction of a joint finite product from marginals are explicit mathematical background; the Lean product targets formalize the resulting marginal risk model.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI ChatGPT developed the mathematical argument, paper, Lean draft, and exact checker. A separate coordinating agent reviewed the mathematics and statement alignment. No human line-by-line proof review or author endorsement is claimed. Apache-2.0, inherited from the repository.
