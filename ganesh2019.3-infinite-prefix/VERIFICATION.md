# Verification record

**Status:** source-reviewed, uncompiled proof draft. **Catalogue:** Partial. **Scoped result:** Claimed.

## Completed

- Mathematical review of the first-family obstruction, six-edge common component, actual ordered-prefix absorption, inverse-power moment argument and near-linear parameter family.
- Literal finite coin-tree definitions, actual word channels, complete clade recursions and exact finite-cylinder consistency in Lean source.
- Review against pinned Mathlib declaration signatures for convexity, ordered powers, finite sums and list-prefix identities.
- Independent exact and implementation checks recorded in `checks/results.json`:
  - 1,976 chord inequalities;
  - 93 literal word-transition laws and 387 append identities;
  - 720 word-level and 336 branching inverse-moment bounds;
  - 22 near-linear parameter certificates and three explicit constants;
  - 32,896 exact first-bit broadcast histories;
  - 320 literal-word coupling and suffix-extension cases, including 119 covered-prefix cases.
- 25 matching independent Challenge/Solution target statements.
- 36 definition commands copied from the proof library into the independent Challenge.
- Source scan: no proof holes or added axioms in the library/Solution; intended holes only in Challenge.

The independent checks do not establish the infinite families by enumeration. They check the laws, identities and implementation used by the all-size written argument.

## Not run

Lean elaboration/compilation, kernel verification, runtime axiom audit, official Palomar Comparator, NanoDa, or external submission. Elaboration issues can remain. Independent human specialist review and exhaustive novelty verification are still pending.

PDF rendering, archive integrity and metadata validation are recorded by the coordinating review when completed; they do not change the formal verification status.

## Coordinating package review

The final 6-page PDF was rendered from the supplied TeX and visually reviewed on
every page. There are no overfull boxes or unresolved LaTeX references. The metadata
passes the included official v0.4 JSON schema. `checks/package_report.json` records
static target-header parity, pinned dependencies, source hashes, and the explicit
uncompiled status. The archive builder verifies byte-for-byte contents and SHA-256.
