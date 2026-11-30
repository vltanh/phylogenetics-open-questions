# Verification record

Date: 29 November 2026 (Chicago).

## Status

**Result status: Claimed** for `hendy2003.3`: an arbitrary-taxon clock likelihood branch-and-bound method with finite absolute or multiplicative objective certificates.

**Formal status: complete source-reviewed, uncompiled proof drafts.** No Lean invocation, elaboration, kernel check, axiom-extraction execution, Comparator run, NanoDa run or Palomar upload was performed. Independent computations cannot establish that Lean accepts the sources.

The implementation libraries and Solution contain no `sorry`, `admit`, custom `axiom`, `unsafe` or `native_decide`. Only the independent Challenge has intentional holes: exactly 59. Mathlib is pinned to commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` with Lean `v4.37.0-rc1`. Comparator permits only the three standard axioms and enables NanoDa for later checking.

## Exact implementation checks

The saved `checks/check_results.json` records:

- 1,069 rooted topologies and 2,902 compatible rankings across two through six taxa, with expected counts and deletion/restriction checks.
- 708 site-probability evaluations, including **205 direct hidden-state-sum comparisons** with the pruning algorithm; 10 probability normalization checks.
- 5,184 interval inclusions, 24 likelihood-modulus comparisons and 96 boundary-to-interior comparisons.
- 140 exact restricted-model identities and 15 projected recursive cherry-bound checks.
- Two strict three-taxon prefix certificates eliminating 70 disjoint five-taxon completions.
- Three complete searches: one five-taxon multiplicative certificate and CFN/JC three-taxon boundary-supremum examples requiring parameter subdivision.
- An interrupted search that returns `Partial` with a valid interval, and three invalid-input rejections.

All mathematical calculations use Python `Fraction` and integer combinatorics. Decimal approximations appear only in explanatory reporting. The actual search does not evaluate logarithms or optimize with floating point.

## Source and metadata checks

`checks/source_audit.py` passed: all 59 theorem headers agree literally among source modules, target manifest, Challenge and Solution. Shared definitions agree literally; Challenge imports only Mathlib and Solution imports the proof library. Proof-source hygiene, strict comparator configuration, target alignment and the pinned dependency revision are checked.

`lean/scripts/sync_challenge_defs.py --check` passed. Metadata passed the official v0.4 JSON schema. These are source/schema checks, not Lean compilation.

## Independent mathematical review

The parent reviewed the polynomial clock compactification, finite-edge density, actual pruning Lipschitz modulus, dyadic coverage and finite maximization, interval and midpoint certificates, finite-state termination and relative stopping. A separate research agent independently reviewed those finite-search targets, pinned-source API usages, projection normalization and CLI control flow. No mathematical defect was found in those reviews.

The manuscript clearly separates the finite-chart Lean theorem from the graph enumeration and imperative queue. The paper supplies deletion/insertion coverage, linear-extension completeness, the current-frontier invariant and its preservation, and the finite-state argument for the actual longest-coordinate split. The generic main theorem's pendant-span hypothesis proves positive likelihood; valid ranks on every actual edge give finite positive edge lengths. Uniform one-leaf marginals justify the extra executable `1/q` site clipping. A winning supplied seed may have unit increments at tied incomparable heights.

The reviewer corrected two reporting details: the initial prefix has **one taxon**, and only 205 of the 708 site evaluations use the independent direct hidden-state calculation. Both are reflected in the manuscript and record.

## Scope limits

The absolute scale is raw ordered-pattern likelihood. Relative mode certifies `U/B ≤ 1 + ρ`; `depth_bound_tolerance = ρ B₀` is only a sufficient uniform-depth tolerance. It is not the promised final absolute gap. Finite accuracy does not imply exact ML topology selection, a unique optimizer or finite-length attainment.

The eight CherryBounds files and cherry-bound CLI are reused unchanged from PR 231. Basic equal-input definitions and pruning proofs adapt PR 219. Prior interval ML methods are credited to Sainudiin and Yoshida. No novelty claim is made for those components.

## PDF review and final source state

The nine-page PDF was built with `pdflatex`, rendered with Poppler, and all nine pages were visually inspected. Equations, theorem numbering, the correspondence table and bibliography are readable without clipping. The final log has no overfull boxes or unresolved references. Render images and transient TeX files are ignored by version control and excluded from the submission archive.

After the final reporting corrections, the exact checks passed again. The audit also verified that all eight reused CherryBounds modules and the cherry-bound CLI are byte-identical to their source package. The saved `checks/audit_results.json` records the 59-target and official v0.4 schema checks. No Lean-related command was run.
