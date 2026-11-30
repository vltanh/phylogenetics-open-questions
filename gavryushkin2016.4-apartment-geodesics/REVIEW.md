# Review record

**Overall status: Partial.** Mathematical claims are draft research claims. Lean is source-reviewed and uncompiled.

The mathematical derivation was independently read by the coordinating agent and the time-tree-priors agent. Their reviews checked the globally fixed graph-basis inner product, rank-one projector identity, equal-time gluing, feature lower bound, apartment lifting, support recognition and caterpillar parent construction. The global lower bound was retained explicitly so that an unproved assumption of apartment convexity does not enter the proof.

A concrete storage mismatch was found in the first implementation: it retained all input pair tables. The implementation was changed to stream two passes, giving the stated `O(n²+mn)` storage, and the exact suite was rerun successfully. Equal-time parent–child refinements are canonicalized before extracting clades, so a redundant zero-length resolution does not create a false recognition obstruction.

Graph proof scripts were checked against the pinned Mathlib source for actual connectivity, acyclicity, finite edge cardinalities, unordered-edge equality and finite minima. The finite matrix, norm and sum interfaces were source-inspected. No compiler was invoked. The source replay check verifies 66 literal target signatures and complete independent proof replay; it does not establish elaboration.

## Generalized flag-certificate extension

The coordinating agent and author agent independently derived the downset formula for threshold subspaces and checked its basis independence. The review explicitly required tied-event refinement invariance, whole-eigenvalue prefix tests, and a minimizing-geodesic existence argument before calling rejection a strict lower bound. Those arguments now appear in Lemma 9 and Theorem 11.

The additional exact suite compares 2,630 coordinate-prefix tests with an independently enumerated catalogue of all small set partitions, verifies 654 reconstructed path points by independently computed spectral projectors, and checks changed bases, relabelings, tied/refined endpoints, larger trees, and the crossing-quartet family. Results are in `checks/flags_results.json`. The new Lean module proves the partition-difference-span dimension by an explicit collapse map and rank-nullity. Its basis, finite sum, kernel, and dimension APIs were checked against the pinned Mathlib source; compilation remains unperformed.

A proposed extension using diagonal projection as a retraction for every adapted basis was rejected after an exact five-taxon counterexample. It is recorded in the source/research audit and implemented as a regression fixture. No general retraction or mean theorem is claimed for the larger flag-certificate class.

Recorded exact checks are in `checks/results.json`. Publication-priority review, human mathematical review, Lean elaboration, kernel/axiom verification, Comparator/NanoDa execution and external Palomar submission remain pending. No success at any of those gates is asserted.

## PDF and archive review

The original six-page PDF was rendered and every page visually inspected before the generalized flag extension. The build uses Latin Modern vector fonts to avoid a missing bitmap author-footnote font. The revised manuscript received the separate final review below.

The revised nine-page PDF was rebuilt twice, rendered in full, and visually inspected on November 29, 2026, including enlarged inspection of the new flag-certificate section and examples. No clipping, overlap, layout warning or unresolved reference was found. The generalized exact suite, including the failed-retraction fixture, passed; the literal replay contains 66 targets and the official v0.4 metadata schema validates. The deterministic revised archive was then rebuilt and checked against all current source bytes.
