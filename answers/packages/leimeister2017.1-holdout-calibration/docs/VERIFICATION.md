# Verification record

The mathematical argument was developed and reviewed by two agents. An independent reviewer checked the selection factorization, event/cell recovery, selected mixing-weight recovery, the exact perturbation identity, full DNA-pair ambiguity, and the literal leaked-selector example. That reviewer also independently enumerated complete finite records without using the estimator implementation.

The exact Python checks and static synchronization checks were run successfully. Their machine-readable outputs are in `checks/verification.json`, `checks/independent-verification.json`, `checks/static-audit.json` and `checks/metadata-validation.json`. The manuscript was rendered with pdfLaTeX and all seven pages were visually inspected; the final log has no overfull box or unresolved-reference warning.

The Challenge imports only Mathlib and copies the canonical definitions exactly. All 47 public theorem interfaces are duplicated exactly in the Solution; the source checker regenerates and compares these files. The Solution proves each target through the corresponding library theorem. The theorem-to-paper map includes the explicit scope of every target.

 There are no source admissions or custom axioms in the library or Solution, but this does not establish successful elaboration or exact axiom dependencies. Intended Challenge holes are excluded from the admission count. These files are prepared for later mechanical verification and Palomar submission review; submission and acceptance are not claimed.

The following are outside the formal claim: the external Hoeffding theorem, the standard JC logarithmic interpretation, Python refinement, whole-genome probabilistic construction, dependent-window consistency, actual FSWM greedy assignment and empirical accuracy superiority.

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron.
