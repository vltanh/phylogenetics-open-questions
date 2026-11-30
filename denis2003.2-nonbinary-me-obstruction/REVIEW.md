# Independent review record

Date: 2026-11-29. Review performed by OpenAI ChatGPT agents; no human peer review is claimed.

## Mathematical and source review

The root and polytope research agents independently reviewed the star normal equations and
unique minimization, binary fitted-length formulas, complete quartet comparisons, ordered-weight
criterion and sharp range inequality, finite-block grafting residuals, and sharp score-order
robustness. The source works with actual least-squares losses, not an assumed optimum oracle.

The root added the explicit wrong-binary NNLS certificate. An independent symbolic expansion
verified its exact loss gap for both wrong splits: a nonnegative quadratic term plus
`(512/33) * internal_length`. The quartet witness is strictly positive on the unresolved star;
the NNLS binary witness has a zero fitted internal edge, explicitly allowed in that formulation.

The review clarified that the graft formalization sums over ordered pairs, exactly twice the
paper's unordered-pair loss with zero diagonal residuals; the minimizers are identical. Generic
compatible-split/path representations and injectivity are credited background, not an undeclared
Lean graph theorem. Radical and reciprocal restatements are elementary scalar interpretations
of the formal polynomial inequalities. The original nonbinary-candidate interpretation is explicit.

A separate final structural audit checked all local import paths, all ten proof/definition modules
in the enforcing audit, all eighteen solution wrappers, and the dependency pins.

## Completed checks

- Independently reran `python -B checks/verify.py`: 90 star projections, 270 binary projections,
  270 quartet classifications, 8,855 weight-range cases, 97 positive-family cases, 30 literal
  binary-subtree grafts, 256 robustness vertices, 64 NNLS active faces and 100 loss identities.
- `python -B lean/scripts/sync_package.py --check`: 18 exact statement interfaces, literal
  independent definitions, no source admissions/custom axioms in library/Solution.
- Validated metadata against the official formalization.yaml v0.4 JSON schema. The optional
  actual-axiom list is omitted because no dependency extraction has been run.
- Compiled the LaTeX paper and rendered every page for visual inspection.
- The archive builder checks every archived byte and records SHA-256 hashes.

## Pending verification and source limits

Lean elaboration/compilation, kernel validation, executable axiom inspection, Comparator and
NanoDa were not run, as requested. Source review and exact arithmetic checks do not replace
kernel validation. The enforcing audit permits only `propext`, `Quot.sound` and `Classical.choice`.

The original 2003 discussion was inaccessible. The exact question and candidate interpretation
are attributed to the catalogue; the primary abstract and nearby literature were checked.
RESEARCH.md documents these boundaries. Historical priority remains provisional pending
specialist review. No external submission is claimed.
