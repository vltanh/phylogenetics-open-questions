# Verification record

**Formal status: complete source-reviewed Lean draft; uncompiled.**

The authoring agent reviewed all mathematical steps and proof declarations. The coordinating agent independently audited the actual graph construction, transfer endpoints and rational dates. A separate agent read all five Lean modules against the paper and checked referenced finite-cardinality APIs in the pinned Mathlib source. All reported source issues were incorporated. This is not compiler, kernel or human peer verification.

## Executable checks

`checks/verify.py` enumerated 22,420 small binary candidates; 6,376 met the input observability assumptions and all passed the literal-graph verifier. Another 155 larger nonbinary inputs passed, reaching 114 vertices and 123 separately identified arcs. Of all accepted cases, 6,064 contained parallel arcs. The smallest example has six vertices, six arcs, one hybrid and reticulation excess one. These are implementation checks, not an arbitrary-size proof.

The verifier independently computes actual degrees, graph reachability and incidence-subdivision reachability, then checks root reachability, vertical paths, species support, distinct-successor forks, transfer incomparability, event placements, exact rational dates, simultaneous donor/recipient arc overlap and count identities. The stored results are in `checks/verification.json`.

## Source and package checks

`checks/audit_sources.py` compares the flattened Solution with the five source modules, verifies all 16 target signatures, confirms that the Challenge changes only their proof bodies, and checks all 50 comparator definitions. It checks for admissions/custom axioms outside the Challenge, validates metadata against the bundled v0.4 schema and checks the pinned project identity. The stored result is `checks/source-audit.json`.

`lean/scripts/build_submission.py --check` checks every saved payload against a deterministic reconstruction of the zip, manifest and checksums. The manuscript is built from `docs/paper.tex` in two LaTeX passes and all rendered pages are inspected for clipping, overflow and table legibility.

No Lean compilation, kernel checking, executed axiom audit, Comparator or NanoDa run has occurred. No external Palomar submission or source-author endorsement is claimed.
