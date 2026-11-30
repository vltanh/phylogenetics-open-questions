# Verification record

Date: November 30, 2026. Question: `gambette2017-challenge.2`.

**Exact finite checks:** On the target graph, five selected triplets are in its 15-triplet display. The single five-cycle gall has four outgoing cut arcs; the pendant cherry's parent is incident to three cut arcs. Four selected core triplets uniquely select one among the 24 labeled four-leaf galls with side leaves on both arms. Exactly one of 10 fifth-leaf attachment sites displays `01|2`. Five real competitor graphs have exact computed masks and pairwise-disjoint omitted-target triplet sets. The `checks/verify.py` script passed all these assertions.

**Independent full enumeration (previously completed):** Starting from 105 rooted trees without duplicate filtering, 3,300 valid one-reticulation and 4,320 valid two-reticulation constructions were checked for inclusion of the selected 5-triplet set. Only two one-reticulation constructions passed, and both were leaf-label-isomorphic to the target. Independently, 92 directly embedded triplet checks matched the reticulation-switching algorithm. These are finite corroboration of the paper proof.

**Component enumeration:** A separate checker enumerated 153 four-taxon and 2,880 five-taxon networks up to leaf-label-preserving isomorphism. At each size only the manuscript’s network passed. The proof handles the outgroup-above-a-gall and one-sided-gall cases explicitly.

**Lean checks:** The pinned build and `lake env lean scripts/Audit.lean` passed for the library and Solution. The five targets depend only on `propext`, `Classical.choice` and, for the four-leaf table, `Quot.sound`. Full network uniqueness and minimum defining-set size are proved in the manuscript. Comparator, NanoDa and external Palomar submission remain pending.

**Manuscript:** Six-page LaTeX PDF, rebuilt from the revised source. The paper's lower bound says the five omitted sets have union cardinality 11, not 15; the proof needs only their pairwise disjointness.

**Packaging:** Deterministic ZIP with internal manifest, top-level SHA-256 manifest, archive SHA-256 checksum and independent readback. `checks/build_package.py --check` detects byte differences. All source files are under one question directory, not mixed with other questions or PR work.

**Novelty:** Original 2017 sufficient result, source gall-count bound, triplet/cluster implication and older encoding work are explicitly credited. Prior repository screening `neighbor-net.1` was not a proof attempt. Publication priority remains subject to a specialist literature review.
