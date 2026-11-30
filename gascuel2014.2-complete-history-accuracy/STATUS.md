# Status

- **Question:** `gascuel2014.2`.
- **Catalogue status:** **Partial** — the broad question includes settings outside this model.
- **Scoped mathematical results:** **Claimed** — exact accuracy, complete edge-record equivalence, finite bounds, critical constant five, and both necessary-and-sufficient threshold criteria for every homogeneous symmetric binary rooted tree.
- **Prior work:** the binary score enumeration, Fitch algorithm, and MAP/parsimony equivalence are published results and are credited; the sufficient square-root scale has a prior unrooted analogue.
- **Lean:** source-reviewed uncompiled proof draft. Central manuscript theorem statements are represented, including infinite limits and both converses. No new proof axioms or admissions appear outside Challenge placeholders in the static scan.
- **Verification:** exact Python checks, independent complete-assignment enumeration, independent mathematical/source review, metadata validation, and PDF inspection. No Lean compilation, kernel replay, Comparator, NanoDa, external submission, peer-review acceptance, or priority guarantee is claimed.
- **Suggested PR label:** `Partial`; optionally `Claimed` if multiple result-status labels are supported.

## Continued root-prior work

`docs/prior-extension.md` now covers all root priors in the homogeneous binary model: exact five-state O(n)-arithmetic MAP accuracy and the same sharp threshold for varying priors. Exact checks cover 258 literal MAP cases and 3,840 parameter/topology prior-sandwich cases. **Additional Lean formalization: partial.** The addendum's algorithm-to-actual-history bridge and three new limit laws are not covered by the existing 43 Palomar targets. The original binary-uniform result and its archive are unchanged; heterogeneous edge channels remain open.
