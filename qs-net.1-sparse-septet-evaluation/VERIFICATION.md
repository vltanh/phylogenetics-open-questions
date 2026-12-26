# Verification record

**Question: Partial. Theorem results: Claimed. Formal verification: source-reviewed, uncompiled.**

## Completed

- Original QS-Net formula and released C++ implementation inspected; 72 distinct coefficient rows matched at commit `d121ba9cea8105caed4bd0836ec23f8347935646`.
- The source-paper six-taxon initialization is distinguished from the released implementation's seven-taxon initialization.
- General support locality, candidate completeness, unique ownership, visit/probe counts, star specialization and DNA witness have agent mathematical review.
- The full-split decoder, positive certificate existence, certificate-pool characterization, sparse/dense output bounds and probe envelopes have independent coordinating-agent mathematical and static Lean review.
- Independent static review checked principal Finset insertion, cardinality and minimum APIs against pinned Mathlib. No Lean invocation was used.
- Recorded exact checks: 6,300 local formula comparisons; 256 star-family cases; 1,575 dense positive outputs; 726 generation visits and 144 processed supports; literal DNA weight `1/6` with three nonzero sextets.
- Full-stage exact checks passed for a planted rational table (42 positive full outputs, one balanced), a constant table (84 triple-sided outputs, none balanced), a zero table, and the reversed input/anchor order. The integrated DNA executable returns the single target of weight 1/6.
- 45 unique Challenge/Solution statements match all 26 public Main and 19 public Full theorem headers and the comparator target inventory.
- Challenge imports only `FullDefs`, which imports the pure `Defs` module. Main imports Full, making all targets available to Solution and Audit.
- No admissions or custom axioms in the proof library or Solution; intentional Challenge holes are separate.
- Dependencies pinned. Official v0.4 metadata schema validated.

The complete updated seven-page manuscript was rendered with PDFLaTeX and all seven page images were visually inspected. The final render has no LaTeX warnings, overflowing text or unresolved references. The exact upstream C++ bytes were independently fetched and matched before replaying the 72 source rows. Archive hashes and the content manifest are supplied separately.

## Pending

Lean elaboration, compilation, kernel checking, runtime axiom audit, Comparator, NanoDa, external Palomar submission, human expert review and original-author endorsement have not run. These are **source-reviewed uncompiled Lean drafts**.

The formal model proves rational local-formula and finite visit/probe statements, as well as the flattened full-split minimum, decoder and cardinality bounds. Standard dictionary runtime and memory accounting remain prose; Python execution itself is not formalized. The broad source question remains partially answered: the full-stage candidate algorithm has dense O(n^14) cost and does not improve the article's stated dense bound.

## Checkpoint boundary

The circular-input runtime route is not a claimed theorem. Its retained script checks 18,432 binary seven-term identities, 56 uniform eight-position witnesses, and 37 convex eight-position patterns. The arbitrary-taxon relabeling, weighted algebra, prefix-survival induction and full asymptotic counting still need a matched paper/Lean proof. These local checks do not establish a global Θ(n^11) runtime result.

## Independent package audit

`python checks/static_review.py` checks all 45 public targets, library/Challenge/Solution statement equality, correct proof-wrapper references, the pure-definition import boundary, admission-free proof sources, metadata alignment coverage, dependency pins, official v0.4 schema, local links, the manuscript PDF and included license. These source/package checks do not run Lean.
