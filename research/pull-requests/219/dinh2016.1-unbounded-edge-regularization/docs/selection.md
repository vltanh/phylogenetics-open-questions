# Selection record — 29 November 2026

**Question status: Claimed.** The exact upper-cap-removal request is answered
by uniform concentration on the unbounded domain and regularizer-imposed
localization, with an explicit observable cap on every fitted branch. The
retained pendant floor is part of the original setting. The separate
adaptive-rate programme and removal of the pendant floor remain outside scope.

## Scope and duplication audit

The task targets theoretical entries in the catalogue's **Statistical consistency and model misspecification** family. At base commit `0960bcc7ac47dc7e28b8be676aaefecac5665507`, the family contains 96 entries, including 75 theoretical questions. The continuation audit inspected all 213 pull requests returned by the repository search (open and closed, through PR #213), the question and draft catalogues, existing question directories, and retrieved prior-attempt records. Exact question identifiers were compared with titles and bodies. Citation-only name matches were not treated as previous attempts.

This is a bounded duplication and literature audit, not a guarantee of priority or novelty. The manuscript and `literature.md` state the mathematical scope and source-access limits.

Previously attempted questions were excluded, including `susko2004.1` ([#11](https://github.com/vltanh/phylogenetics-open-questions/pull/11)), `fischer2010.1`, `fischer2010.2`, `janson2004.2`, and `lambert2013.1` ([#32](https://github.com/vltanh/phylogenetics-open-questions/pull/32)), and `yang1994-statistical.3` ([#65](https://github.com/vltanh/phylogenetics-open-questions/pull/65)). The preceding batch's `cavender1981.4`, `britton2007.2`, and `scotland2015.2` were also excluded ([#177](https://github.com/vltanh/phylogenetics-open-questions/pull/177), [#178](https://github.com/vltanh/phylogenetics-open-questions/pull/178), [#185](https://github.com/vltanh/phylogenetics-open-questions/pull/185)).

## Parallel priorities

| Priority | Question | Original date | Reason |
| --- | --- | --- | --- |
| 1 | `hendy2003.4` | 2003 | An algorithmic multistate likelihood bound extending the authors' cherry reduction to a broad model class. |
| 2 | `susko2011.3` | 2011 | A finite-sample likelihood argument for consistency when a quartet's internal edge shrinks more slowly than the root-sample-size scale. |
| 3 | `dinh2016.1` | 2018 publication | Remove the known upper branch-length cap through uniform likelihood control and coercive regularization. |

The directory name `dinh2016.1` follows the catalogue identifier; its publication year is 2018. Each question has one directory and one draft PR. No catalogue entry is marked solved by this batch. The reference layout is `fischer2025-perfect.3-fixing-taxon-extremum`.

## Parked route: `chor2000-likelihood.2`

This older question was investigated first. The original paper uses the observed spectral values as counts of complementary site-pattern pairs. A continuum of optima at a completely randomizing edge would rely on the infinite-edge boundary. The analytic conjecture is directed at finite edges. Inspection of the [primary paper](https://www.cs.tau.ac.il/research/benny.chor/MBE.pdf) therefore ruled out presenting that boundary construction as a solution. The route was parked, and the agent moved to `hendy2003.4`. No finite-edge resolution was established and no PR is claimed for it.

## Verification terminology

The paper and Lean source are reviewed together, with independent finite checks. No Lean compilation, elaboration, kernel checking, Comparator, or NanoDa run is claimed. Challenge-file placeholders are intentional submission targets; implementation and solution files must contain no proof holes. The Palomar package is structurally prepared for submission; it has not been submitted or accepted.

## This question

The selected target is the authors' explicit proposal to extend uniform likelihood convergence to unbounded edge lengths and then use regularization to localize optimizers. The known positive pendant-length floor is retained; the known upper edge cap is removed. The finite-state pruning, covering, concentration, and regularization interfaces are made explicit. Classical identifiability and properness of the phylogenetic metric space must be distinguished from newly proved concentration and localization lemmas. Quantitative inverse inequalities may be supplied on the localized compact set; no unproved global inverse bound or blanket transfer of every original rate is claimed.

A final direct repository search for each of `hendy2003.4`, `susko2011.3`, and `dinh2016.1` returned no existing PR before publication of this batch.
