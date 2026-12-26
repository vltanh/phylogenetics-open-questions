# A strict Yule-PDA comparison for rooted and unrooted cherry counts

**Claimed: complete mathematical answer to `choi2020.1`.** The pinned Lean
build, all 18 original targets, both Comparator kernels, and an exhaustive
280-declaration axiom audit passed on December 1, 2026. This is our unpublished
claim; no verified complete literature resolution was found. External Palomar
submission and human peer review have not occurred.

For every number of leaves `n >= 4`, let `dY(n)` and `dP(n)` be the distances
between rooted and unrooted cherry-count distributions under YHK and PDA.
The draft proves

\[
d_Y(n)\le\frac4{(n-1)(n-2)}
<\frac{2n(n-1)}{(2n-5)(2n-3)(n-2)}\le d_P(n).
\]

This settles the requested comparison strictly, and proves that the YHK
distance tends to zero. It also derives the exact signed law

\[
U_n(k)-R_n(k)=\frac4{(n-1)(n-2)}
\bigl(R_{n-2}(k-1)-R_{n-2}(k)\bigr).
\]

The initial example is exact: `dY(4)=2/3 < 4/5=dP(4)`.

## Contents

- [Paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Concrete definitions](lean/CherryTV/Defs.lean), [probability laws](lean/CherryTV/Laws.lean),
  [signed identity](lean/CherryTV/Gradient.lean), [means](lean/CherryTV/Moments.lean),
  and [comparison and convergence](lean/CherryTV/Comparison.lean).
- [Palomar Challenge](lean/palomar/CherryTV/Challenge.lean) and
  [Solution](lean/palomar/CherryTV/Solution.lean), each importing only Mathlib;
  [configuration](lean/palomar/CherryTV/comparator.json) and
  [metadata](lean/palomar/CherryTV/formalization.yaml).
- [Standalone submission archive](submission.zip), [instructions](SUBMISSION.md),
  [literature audit](SOURCES.md), and [selection record](SELECTION.md).

## What is new, and what is credited

Choi, Thompson and Wu (2020) posed the comparison. The cherry-count growth
recurrences, exact PDA means, and an exact expression/asymptotic for the PDA
distance were already established in that paper and Wu-Choi (2016). This draft
claims the signed identity, the all-order strict comparison, and its explicit
YHK bound. Searches found no earlier resolution; novelty remains subject to
expert review. This is not a claim to invent a recurrence-based calculator.

## Exact formal scope

The Lean functions are the actual finite probability recurrences, with count
index `k` meaning `k+1` cherries. They assume no normalization, support, moment
formula, signed identity, or distance comparison: these are derived. The
paper's new results use the same recurrence algebra, finite sums, and polynomial
certificate as the source proofs. The standard identification of these recurrences
with random phylogenetic trees is cited background. Raw tree graphs and a
formal refinement of the Python calculator are outside the Lean project.

Eighteen independent Challenge/Solution targets match the library statements
and canonical definitions exactly. The only proof placeholders are the 18
intentional Challenge holes. Library and Solution source contain no admissions
or custom axioms. The executed audit finds only `propext`, `Classical.choice`, and `Quot.sound`.
All 38 original theorem/lemma headers, mathematical definitions, Challenge
statements, and Comparator configuration are preserved. See the
[verification and source-scope report](docs/VERIFICATION.md).

## Reproduce

```sh
python checks/verify.py
python checks/audit.py
python checks/package.py --check
python checks/cherry_tv.py 20
```

The mathematical checks use Python's standard library and SymPy. The static
metadata audit also uses PyYAML and jsonschema. Recorded checks cover 847
independently weighted tree shapes on 4-12 leaves, 13,188 pointwise instances
of the signed identity, four laws through order 160, and the symbolic positive
polynomial. These finite computations validate the implementation; the
all-order argument is an induction, not an extrapolation from the checks.

Lean/Mathlib are pinned to `v4.37.0-rc1`, Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The executed commands and standalone reproduction steps are in
[SUBMISSION.md](SUBMISSION.md). Build the manuscript with `pdflatex paper.tex`
twice from `docs/`.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI ChatGPT (GPT-6 Astra Pro) and
parallel agents developed and reviewed the argument, source drafts, and package.
No human expert review is represented. Apache-2.0; see [LICENSE](LICENSE).
