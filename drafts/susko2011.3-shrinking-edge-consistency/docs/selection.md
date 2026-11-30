# Selection record — 29 November 2026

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

The selected target is consistency of maximum likelihood above the root-sample-size scale for a shrinking internal quartet edge. The actual symmetric finite-state quartet law is used, and all five edge parameters may be fitted. A deterministic likelihood-to-distance inequality, exact iid sampling moments, and wrong-topology correlation identities yield a finite-sample risk bound. The theorem does not assume known or equal pendant lengths. Positive finite true pendant lengths and the stated symmetric-model assumptions remain essential to the claimed application. Original-paper full-text access and prior asymptotic results are documented in the literature record; the scope is not represented as a resolution for every substitution model or every growing-taxon regime.

A final direct repository search for each of `hendy2003.4`, `susko2011.3`, and `dinh2016.1` returned no existing PR before publication of this batch.


## Continuation status

**Partial.** The initial symmetric-quartet case has been strengthened to arbitrary fitted single-class Markov matrices and a full-pattern quartet-witness theorem. Standard quartet restriction and CTMC identities give an application to every fixed number of taxa. Rate mixtures and the original article's unretrieved complete model scope remain open here. The current result is updated within PR #216; no second PR is opened for this question.
