# Research and verification status

| Item | Status | Scope |
|---|---|---|
| Catalogue question `qs-net.1` | **Partial** | Sparse septet evaluation is improved; no improved dense full reconstruction bound is supplied. |
| Manuscript theorem results | **Claimed** | Mathematical arguments and independent agent review; human expert review remains pending. |
| Lean proof drafts | **Source-reviewed, uncompiled** | All 45 public theorem statements are submission targets; no admissions or custom axioms occur in the proof library or Solution. |
| Exact executable checks | **Passed** | Local septets, DNA witness, arbitrary rational full-stage fixtures, constant cancellation, zero input and anchor invariance. |
| Palomar package | **Prepared** | Independent Challenge statements, Solution wrappers, comparator and official v0.4 metadata; external submission and acceptance are not claimed. |
| Circular-input runtime argument | **Checkpoint only** | Finite ingredients pass; arbitrary-taxon and source-expansion bridges remain unfinished. |

## Claimed mathematical results

The manuscript proves an exact sparse septet algorithm, its visit/probe bounds and dense output barrier, the full four-sextet star family, and a literal DNA obstruction to the paper's six-taxon initialization rationale. It distinguishes that rationale from the released program's seven-taxon initialization.

The full-stage extension proves an exact decoder for every positive balanced full split, using an anchored triple and a minimizing opposite quadruple. The positive balanced output count is at most the number of positive anchored septets, and at most `C(n−1,2)C(n−3,4)`. The reconstruction executable verifies decoded candidates and separately enumerates all three-sided full splits. Its O(n^14) dense bound is not a dense speedup.

## Pending and excluded claims

Lean elaboration, kernel checking, Comparator, NanoDa, runtime axiom inspection, human expert review and original-author endorsement have not run. Source review and exact Python checks are not substitutes for kernel verification.

No global Ω(n^11) circular-input lower bound is claimed. [RESEARCH.md](RESEARCH.md) records the conditional argument, finite evidence and missing proof obligations. No claim of statistical consistency, species-network identifiability or complete C++ pipeline verification is made.
