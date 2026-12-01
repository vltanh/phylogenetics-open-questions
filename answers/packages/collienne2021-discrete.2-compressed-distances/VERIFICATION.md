# Verification record

The integrated package was checked on 30 November 2026 using Lean `v4.37.0-rc1` and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The unpublished complete answer remains **Claimed**.

## Formal checks

- The complete pinned build and dependency audit pass for all **111 original targets**. Successful build evidence is integration batch 3602, with the final documentary refresh checked in batch3603.
- Independent Comparator accepts all 111 targets using both **NanoDa** and **Lean default** kernels. Challenge has independent copied definitions and intentional target placeholders; Solution is a standalone full replay and never imports Challenge.
- The enforcing whole-library audit checks **589 declarations**. A separate audit checks **583 declarations** in the standalone replay. These are two compilations of the same mathematical development, not 1,172 distinct research statements. Both reject dependencies other than `propext`, `Classical.choice` and `Quot.sound`.
- All **111 original library theorem statements**, the complete definition module, the Challenge and the Comparator configuration are preserved against the immutable PR #208 archive. The last three are byte-identical. There are no proof-development admissions or added project axioms.
- The repairs update the existing function-update lemma name, reduce a true conditional, use current indexed-induction constructor fields, type existing conjunctions explicitly, give the already existing interval length parameter, and control simplification of suffix conditions. No construction, target, assumption or conclusion changes.

Reproduce from `lean/` with `lake build`, `lake env lean scripts/Audit.lean`, `lake env lean scripts/FullAudit.lean`, `lake env lean scripts/FullSolutionAudit.lean`, and `lake env lake comparator --config=palomar/CompressedDCT/comparator.json` in a provisioned Comparator environment. Evidence is retained under `~/.local/state/agent-scratch/phylogenetic-pr-integration/compressed-dct/`; build caches and private scratch are excluded from the submission archive.

## Independent executable checks

`python checks/verify.py` passes again with the deterministic report in `checks/verification.json`:

- 1,526 exhaustive ordered clock profiles, checking exact endpoints and costs.
- 395 raw trees and 931 undirected edges, with neighbours generated independently.
- 33,060 unordered input pairs including diagonals, compared against graph BFS; every compressed witness expands to legal unit moves and the correct final tree.
- 96 random pairs up to nine taxa compared against the literal source protocol, with reversal checked.
- Six hundred-digit-height pairs up to 100 taxa, replayed without expansion.
- Four invalid-input cases rejected.

Finite checks support the independent Python implementation. They do not replace the proof for arbitrary n and m. The advertised operation count applies to `check=False`; diagnostic invariant checks deliberately add clade-set work.

## Source and formalization boundaries

The published FindPath+ optimality and already-fixed target-clade invariant are mathematical background, not custom axioms. The hand proof identifies the source algorithm’s phases with the formal event script; Lean proves the new full-state and exact-cost compilation and finite bounds. The final distance-transfer theorem retains the published source conclusion as an explicit parameter. Instruction-level complexity, extraction/refinement of Python and general rooted-tree clade laminarity remain manuscript/background applications.

Collienne’s 2021 thesis p.78 already suggests long-move compression. The manuscript credits it; the proposed extension supplies the stable whole-gap transformation and uniform quadratic operation analysis. The reviewed literature did not establish a complete published resolution of that bound. See [SOURCE_AUDIT.md](SOURCE_AUDIT.md).

## Documents and package

The official bundled v0.4 metadata, all source/header/replay synchronization checks, rebuilt six-page PDF, deterministic ZIP and payload hashes are checked during integration. All six rendered pages were visually inspected, with no overfull boxes or undefined references. No external Palomar submission, acceptance, human specialist review or source-author endorsement is claimed.
