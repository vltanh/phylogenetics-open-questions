# Source and prior-work audit

Review date: 29 November 2026 (client date). Status: bounded literature and complete fetched-history search, not a universal priority guarantee.

## Original question and source

Catalogue ID `tran2017.1`, family **Heuristic alignment**, kind **theoretical**. The question concerns monotonic gap growth and early-global-best trapping in the particle swarm approach; page 16, “Approaches for future work.”

Quoc-Nam Tran and Mike Wallinga, *A Novel Method for Multiple Sequence Alignment Using Morphing Techniques*, Journal of Health Informatics & Management **1:2**, article **1000107** (2017), [DOI](https://doi.org/10.4172/jhim.1000107).

- [Publisher HTML](https://www.scitechnol.com/peer-review/a-novel-method-for-multiple-sequence-alignment-using-morphing-techniques-TfBd.php?article_id=7066).
- [Primary 17-page PDF](https://www.scitechnol.com/download.php?download=peer-review-pdfs/a-novel-method-for-multiple-sequence-alignment-using-morphing-techniques-h8f4.pdf).
- Algorithms 9/10: floor, sign-zero, ceil and surviving suffix read directly from the primary PDF; pages 14–15. Algorithm 13 and its common-parameter explanation: pages 15–16. The root reviewer independently inspected screenshots of the relevant source pages.
- Algorithm 10 as printed has a fresh draw inside Algorithm 9; the page-16 mapping discussion replaces all random calls by one passed parameter. The two theorems cover these separately.
- At `r=0`, `ceil(k*r)=0`, but no prefix removal takes place and `A1` is still morphed. Effective prefix length is `max(1,ceil(k*r))`. At `r=1`, Algorithm 9 overshoots unequal endpoints; it is therefore excluded from the original routine. The repair intentionally includes both endpoints.
- Original executable/source repository was not retrieved. Claims concern the published pseudocode, not an unseen implementation.

The related conference item *UPS: A New Approach for Multiple Sequence Alignment Using Morphing Techniques*, BIBM 2017, pp.425–430, [DOI](https://doi.org/10.1109/BIBM.2017.8217686), was located bibliographically. Its full text was not used as evidence for algorithm details.

## Earlier mathematical background

Donald E. Knuth, *Two-Way Rounding*, SIAM J. Discrete Math. **8**(2),281–290 (1995), [publisher](https://epubs.siam.org/doi/10.1137/S0895480194264757), [author manuscript](https://arxiv.org/abs/math/9504228). Cumulative rounding and gap-slot encodings are standard background. The package does not claim to invent a general apportionment theorem; all needed quotient/carry properties are proved directly. The proposed contribution is the exact source-specific inflation extremum and the application of a global budget to the complete three-stage alignment mapping.

## Literature novelty search

Searches used the exact article title, the authors, the distinctive algorithm headings “Particle-Based Minimum Variance” and “Correspondence Mapping Merging Case,” and combinations of morphing alignment, gap inflation, rounding, gap growth, and follow-up correction. Primary publisher text was inspected rather than relying on search snippets. No retrieved source gave the sharp inflation formula or the specific whole-alignment replacement invariant. This is a bounded negative result. The original local-minimum/biological-quality question is not known to be settled by this package or by the reviewed literature.

## Repository audit before starting mathematical work

Base main: `0960bcc7ac47dc7e28b8be676aaefecac5665507`. There were **309 fetched remote refs** available during packaging. Before selection, `git rev-list --objects --all` and `git cat-file --batch` were used to read **8,032 unique historical Markdown, TeX and Lean source objects** reachable from fetched refs, including ledgers, parked attempts, branch-only work and previous source reviews. Searches for `tran2017`, `Wallinga`, and `gap inflation` found **zero matching source objects**. This count excludes catalogue TSV files, which of course contain the question. GitHub PR searches, all states, for `tran2017` and `Wallinga` in `vltanh/phylogenetics-open-questions` both returned no PRs.

The contemporaneous separate package for `tran2017.2` concerns UPS score invariance. It was assigned to another agent after the initial audit and is not earlier repository work on this gap-growth question. No mathematics or files from that question are asserted as results here.

Historical triage was not mistaken for prior work: a catalogue row explicitly marked unattempted or source-inaccessible was not excluded solely for being mentioned. A parked mathematical approach did count as prior work. The oldest-first screening and known literature directions are summarized in `SELECTION.md`.

## Packaging sources

The v0.4 metadata schema is vendored at `scripts/schema/v0.4.schema.json`, from [formalization.yaml](https://github.com/mathlib-initiative/formalization.yaml), commit `99c678e569c7c4c0772db297c5ddd5e4c9b6322e`. Lean/Mathlib pins reproduce the requested reference layout. Comparator semantics were checked against the pinned [Lean Lake CLI help](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/lake/Lake/CLI/Help.lean): `definition_names` lists definition holes, so it is empty for these fixed concrete definitions.
