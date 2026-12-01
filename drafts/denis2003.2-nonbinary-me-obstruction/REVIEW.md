# Independent review record

Dates: 2026-11-29 research review; 2026-11-30 integration verification. Review performed by OpenAI ChatGPT agents; no human peer review is claimed.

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
- `python -B lean/scripts/sync_package.py --check`: 18 exact statement interfaces, shared theorem-free
  definition modules, no source admissions/custom axioms in library/Solution.
- Validated metadata against the official formalization.yaml v0.4 JSON schema. The enforcing Lean audit also extracted the transitive dependencies of all 227 library/Solution declarations, permitting only standard axioms.
- Compiled the LaTeX paper and rendered every page for visual inspection.
- The archive builder checks every archived byte and records SHA-256 hashes.

## Pinned Lean verification and original source alignment

The pinned full build and all 18 original Solution target axiom checks pass. The shipped
enforcing audit checks 227 declarations, including auxiliary declarations, and allows only
`propext`, `Classical.choice` and `Quot.sound`. The shipped Comparator configuration passes
with both NanoDa and Lean default kernels. All 62 original library theorem signatures are
unchanged. Repairs add the required `noncomputable` modifiers to definition-only modules,
expose a normal-equation hypothesis before rewriting, normalize finite indices, close scalar
simplifications, and parenthesize the two summands of the graft orthogonality identity.

The Challenge imports the three theorem-free definition modules. Copying their finite matrix
notation generated different match-helper constants in the two environments; shared imports
make the actual definition identity explicit without importing any proof into the Challenge.
A separate source check confirms unchanged mathematical definition bodies and target types.
The manuscript proof routes are preserved by these repairs.

The original 2003 article was read from the local catalogue paper collection. Section 2,
pp. 66–67, gives the exact object-weight model and restricts both source and candidate trees
to binary shapes. Theorem 2, p. 75, establishes binary consistency. Section 5, p. 76,
proposes allowing nonbinary trees without specifying a truth-only restriction. The positive
star witness refutes an unrestricted extension that admits unresolved candidates. All three
original branch-length conventions agree on these positive fits. Exclusively binary search
with nonbinary truth remains outside the result.

No direct published resolution of this precise object-weighted obstruction was located in
the bounded literature review. Related general WLS counterexamples and linear-score and
edge-estimation theory remain credited in RESEARCH.md. This unpublished complete negative
answer is catalogued as Claimed. Historical priority remains provisional pending specialist
review. No external submission is claimed.
