# Review record

**Overall status: Partial.** Mathematical claims are draft research claims. Lean is source-reviewed and uncompiled.

The mathematical derivation was independently read by the coordinating agent and the time-tree-priors agent. Their reviews checked the globally fixed graph-basis inner product, rank-one projector identity, equal-time gluing, feature lower bound, apartment lifting, support recognition and caterpillar parent construction. The global lower bound was retained explicitly so that an unproved assumption of apartment convexity does not enter the proof.

A concrete storage mismatch was found in the first implementation: it retained all input pair tables. The implementation was changed to stream two passes, giving the stated `O(n²+mn)` storage, and the exact suite was rerun successfully. Equal-time parent–child refinements are canonicalized before extracting clades, so a redundant zero-length resolution does not create a false recognition obstruction.

Graph proof scripts were checked against the pinned Mathlib source for actual connectivity, acyclicity, finite edge cardinalities, unordered-edge equality and finite minima. The finite matrix, norm and sum interfaces were source-inspected. No compiler was invoked. The source replay check verifies 51 literal target signatures and complete independent proof replay; it does not establish elaboration.

Recorded exact checks are in `checks/results.json`. Publication-priority review, human mathematical review, Lean elaboration, kernel/axiom verification, Comparator/NanoDa execution and external Palomar submission remain pending. No success at any of those gates is asserted.

## PDF and archive review

The final six-page PDF was rendered and every page visually inspected. The build uses Latin Modern vector fonts to avoid a missing bitmap author-footnote font; no mathematical text changed. The final TeX run reported no layout or unresolved-reference warnings. The final source-audit update is included. Deterministic archive replay, member contents, source manifest, archive hash and official metadata-schema checks passed.
