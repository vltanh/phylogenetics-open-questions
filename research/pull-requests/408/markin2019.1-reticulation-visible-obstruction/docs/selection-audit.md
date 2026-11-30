# Question selection and prior-work audit

Audit date: 29 November 2026 (America/Chicago). Repository baseline:
`0960bcc7ac47dc7e28b8be676aaefecac5665507`.

## Scope and exclusion rule

The selected catalogue family, **Reconstruction and reconciliation from multiple input
trees**, contains 101 rows marked theoretical. Screening used the current catalogue,
all fetched remote-branch directory trees, all paths in the available Git history,
the complete pull-request index #1–#286, and additional exact-ID PR searches for
the selected questions. Unmerged and historical work counted as previous work.
A negative search result is an audit finding, not a proof of bibliographic novelty.

The repository/history scan found earlier directories for 13 primary question IDs:

| Earlier question | Exclusion evidence |
| --- | --- |
| `libeskindhadas2009.2` | Fixed-time cophylogeny, PR #171 |
| `libeskindhadas2009.3` | Reticulate separator dynamic program, PR #236 |
| `yu2013.5` | Fixed-reticulation inconsistency branch |
| `li2014.3` | Two existing cluster-sequence packages, PRs #51 and #52 |
| `hellmuth2019.1` | TreeNet reconciliation directory on main |
| `hellmuth2019.3` | Folding-gap package, PR #234 |
| `hellmuth2019.4` | Dated HGT extension, PR #276 |
| `wawerka2021.1` | Tree-child ODT-DC hardness, PR #193 |
| `wawerka2021.2` | Switching-pruning package, PR #43; also excludes its journal restatement `wawerka2022.2` |
| `wawerka2021.6` | All-root/shared-tree optimization, PR #270; also excludes the journal restatement |
| `huber2023-computing.3` | Quadratic reconstruction, PR #226 |
| `huber2023-computing.5` | Quota axioms and canonical repairs, PR #269 |
| `bulteau2024.1` | Two line trees, PR #274 |

No prior directory or matching PR was found for either `markin2019.1` or
`wawerka2022.5` in that snapshot.

## Why these questions were selected

Older questions were screened first. Several were already approached in the repository,
already addressed in the literature, or still depended on a broad unresolved problem.
The Markin question offers a direct structural counterexample target. The Wawerka
question offers an explicit algorithmic extension with independently checkable LCA
semantics. These two targets were pursued in parallel. Their separate packages
state exactly which claims were established and which remain open.

- **2007 cluster reduction:** the catalogue's assertion that the three-tree case is
  unaddressed is outdated. A [2025 seminar by Norbert Zeh](https://www.tudelft.nl/ewi/over-de-faculteit/afdelingen/applied-mathematics/discrete-mathematics-optimization/events/seminars-in-discrete-mathematics-and-optimization/dmo-seminar-archives/page-1155168/1)
  announces safety for three trees and for tree-child networks. The [2026 Weller–Zeh
  paper](https://doi.org/10.46298/dmtcs.16446) reports failure for four or more trees,
  citing an unpublished manuscript. Those announcements are credited as prior work;
  their unpublished proofs are not treated as verified here.
- **Temporal-hybridization FPT existence:** existing results, including
  [Borst et al. (2022)](https://doi.org/10.1007/s00453-022-00946-8),
  preclude presenting a generic FPT-existence result as new.
- **2017 allele-pairing heuristics:** [AllCoPol (2020)](https://doi.org/10.1186/s12859-020-03750-9)
  supplies a heuristic successor to the explicit permutation approach.
- **2021 duplication extension:** the [2022 Wawerka et al. journal article](https://doi.org/10.1186/s13015-022-00218-8)
  already gives a duplication-cost dynamic program. The loss/profile question must
  distinguish that published answer from any new extension.
- **General duplication–loss inference and cost profiles:** [To–Scornavacca (2015)](https://doi.org/10.1186/1471-2164-16-S10-S6)
  and [Libeskind-Hadas et al. (2014)](https://doi.org/10.1093/bioinformatics/btu289)
  are relevant prior algorithms. Neither weighted reconciliation nor Pareto profiles
  are introduced here as new general concepts.

## Parked cluster-certificate attempt

A separate agent tried to extract a small explicit cluster-reduction obstruction.
The searches inspected 300,000 generated networks with six taxa and three
reticulations, 300,000 with seven taxa and four reticulations, and 500,000 further
six-taxon/three-reticulation networks using an exact four-taxon marginal test.
The marginal table was built from 29,532 edge-insertion networks with at most two
reticulations. No desired witness was found. These are sampled searches, not
exhaustive classifications or evidence of safety. No new cluster-reduction
theorem is claimed. The search was stopped and the agent moved to independent
review of the successful structural result.

## Research and verification status

The packages distinguish mathematical claims, cited prior results, source review,
finite computational evidence, and kernel verification. Lean compilation was not
requested and was not used in this work. Publication priority and independent
human review remain open; no Palomar submission or acceptance is asserted.

## Targeted literature queries

Searches used the full source titles and author names, as well as the following
combinations; primary papers and their cited predecessors were read for definitions
and scope.

| Target | Search terms | Finding |
| --- | --- | --- |
| Markin 2019 | `"reticulation-visible" "Pareto" Robinson Foulds` | Original paper and related containment/distance work; no later resolution of the stated extension located. |
| Markin 2019 | `"Consensus Clusters in Robinson" generalization orchard` | No prior copy of the present obstruction located. This is not a guarantee of novelty. |
| Wawerka 2022 | `"Wawerka" "conflict resolution" "loss" phylogenetic` | Conference and journal papers recovered; published duplication extension distinguished from the proposed loss extension. |
| Earlier duplication/loss methods | To, Scornavacca, duplication loss, displayed tree | 2015 solver credited; the present package does not claim the first duplication/loss algorithm. |
| Cost sensitivity | Libeskind-Hadas, Pareto, reconciliation, cost vectors | 2014 Pareto approach credited; the general profile idea is prior work. |

Exact selected-ID GitHub PR searches were repeated after the broad audit and still
returned no matching earlier PR for `markin2019` or `wawerka2022.5`.
