# Verification record

**Catalogue status: Partial. Formal oracle advance: verified.** Verification date: 1 December 2026 (America/Chicago).

## Measured formal checks

The full pinned project build passes in batch 3717. All ten original Comparator targets are accepted by NanoDa and the default Lean kernel. Lean is v4.37.0-rc1 and Mathlib is 31ce06eaadf4a200c0e1407c5f10953cf606b8f8.

The enforcing audit imports all four library modules and Solution with `import all`, enumerates every public/private declaration from module data, and rejects any dependency outside `propext`, `Classical.choice` and `Quot.sound`. It passes for 235 declarations. Challenge is excluded and contains the only ten intentional proof placeholders. No solution sorry, admit, extra axiom, unsafe code or native_decide occurs.

All 42 original theorem and lemma statements are unchanged. Defs.lean is byte-identical to the immutable PR archive. Repairs expose existing adjacency cases, construct covers and singleton memberships directly, discharge finite numeral moduli and propositional edge checks explicitly, bridge the indicator to its decidable finite-sum form, and translate equality of oracle decisions to equivalence of the same propositions. The original literal graph constructions, matching/interval arguments, adaptive transcript induction and finite weighted coupling route are retained. No hypothesis, output requirement, graph model, randomness model or constant was changed.

## Independent checks

| Check | Count |
|---|---:|
| Connected chain/biconvex cover graphs |90|
| Connected recognition graphs |116|
| Exact cover optima |90|
| Adaptive transcript couplings |3,232|
| Finite randomized mixtures |204,020|

The fresh standard-library checker output equals research/check-results.json. It independently enumerates vertex orders and cover optima, checks single-entry changes, and uses 202 finite two-cell query trees with five rational seed weights. These checks validate examples; the general proofs are Lean theorems.

Source-interface synchronization, official metadata schema validation, rebuilt PDF visual review and deterministic archive verification passed. The archive check compares actual member bytes, every manifest hash, CRC integrity and checksum against the source snapshot. See checks/integration-verification.json.

## Source question and result status

The complete published original p.189 was read directly: the displayed quadratic bound uses m graph nodes, and the following linear conjecture does not name a representation. Primary Abbas–Stewart(2000), Section 3, explicitly credits O(v+e) recognition/ordering and maximum matching algorithms. This verifies a qualified input-size literature pointer; it does not settle the literal node-linear ambiguity.

The new result is a verified Partial contribution: sparse connected one-entry graph families require pq deterministic baseline queries and at least(1−2ε)pq expected baseline queries for finite randomized algorithms with error at most ε on every input. The cover family is entirely chain/biconvex, with optimum 2 versus 3; the other family is a biconvex caterpillar versus an induced-six-cycle obstruction. These are own unpublished oracle results, not a full literature answer or an end-to-end reconstruction bound. The original PR remains open.

The finite-seed restriction, absence of auxiliary oracle data, approximation postprocessing, direct edge counts and asymptotic/model interpretation boundaries are stated in the paper and PAPER_LEAN_MAP.md. No proof of priority, source-author endorsement, external registry submission or human specialist review is claimed.
