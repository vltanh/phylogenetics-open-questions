# Review and verification record

Date: 29 November 2026. Status: **source-reviewed proof draft; uncompiled**.

## Mathematical and source review

The problem-owning agent checked the proofs, exact-model boundaries, and relevant pinned Mathlib source declarations. The coordinating agent independently reviewed all core files and the paper, including:

- The two-sided factorization transport and its strict positivity, including invisible/empty column cases.
- Necessity of cone equality from positive-image equality, with zero-column masking, a uniform coefficient bound, a compact box, and the limiting source column.
- MRCA construction from finite laminar clades, actual path/separation equivalence, and resolved-row visibility.
- Probability-label and length injectivity, equality of likelihood value sets, profile suprema and attainment.
- The nested-column/principal-upper-set characterization, actual anchor-tree bridge, and equal-or-disjoint positive images.
- The explicit balanced likelihood bound `1/64`, caterpillar value `25/1296`, and final strict profile-supremum argument.
- The richer-law interface: a common encoder must be constructed from the recovered restricted metric; cited MSC sampling consistency and triple metric identification remain standard background, not hidden assumptions of cone equality.

Pinned source APIs checked include matrix-vector scalar/composition/single-coordinate identities, finite-minimum selection, finite products and sums, reciprocal convergence, compact continuous images and closed-set limits, and conditional-supremum bounds. An explicit squared normalization identity was added before the polynomial likelihood-bound tactic, and the limit expression carries an explicit constant to avoid ambiguous inference. The tree-path wording uses the edge **entering** a clade.

No independent human review, Lean compilation, kernel verification, runtime axiom audit, Comparator, NanoDa, or Palomar submission is claimed. Later compilation may reveal elaboration or tactic issues; the archive is a complete draft prepared for that check.

## Executed reproducible checks

`checks/verify.py` uses only integer and `fractions.Fraction` arithmetic. It independently derives triple paths from root addresses and LCA prefixes rather than reusing the clade-separation definition. It checks all 20,013 paths for all rooted binary trees on 3–6 taxa, all 15 nonempty four-taxon covers/1,800 candidate pairs, and 5,691 compatible anchor pairs. The two pair screens produce 600 successful exact factorization/positive-transport checks. It also verifies the five-taxon nontrivial terrace, a duplicate/invisible-column transport, the finite-data bound by exact polynomial coefficients, and five invalid-input rejections. Full counts are in `checks/verification.json`.

The submission synchronization script compares literal target headers and all shared definitions between the modular library and independently imported Challenge/Solution. It scans every library file and Solution for admissions, custom axioms, unsafe declarations, and implementation substitutions. The 71 intentional Challenge placeholders are not solution holes.

Metadata validation uses the included official v0.4 schema and verifies that all 71 alignment targets exactly match Comparator order. The configured audit enforces the allowed axiom set; its runtime remains unexecuted. Dependency pins and the reproducible archive are checked without fetching or building Lean.

## PDF and package checks

The paper is generated from the included TeX. Final PDF text and rendered pages are inspected for clipping, formula rendering, references, result numbering, and agreement with the source. The reproducible ZIP uses fixed timestamps; every archive member is compared byte-for-byte with its source, and SHA-256 hashes are recorded. No build cache is included.

## Remaining work

Run the Lean/Comparator/NanoDa gates in `SUBMISSION.md` before external submission. The mathematical extensions left open are listed in the paper and README. The original question remains Partial because the precise new result concerns shared positive rooted-MSC families and existing model-based terrace discussion is credited.
