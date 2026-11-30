# Species-tree research: second parallel round

Starting revision: `0960bcc7ac47dc7e28b8be676aaefecac5665507`.
Selection and review: 29 November 2026.

## Selection and outcome

The source catalogue is `questions.tsv`. The task's older
`random-notes/questions.tsv` and reference-package paths have moved to this
repository's root. Each question has its own directory, following
`drafts/fischer2025-perfect.3-fixing-taxon-extremum`.

Three agents worked in parallel, prioritizing age, tractability, and a useful
algorithm or characterization. Existing repository claims and open PRs were
screened before selecting the three tracks.

| Priority | Question | Result | Boundary |
| --- | --- | --- | --- |
| 1 | [wilkinson2007.6](../../drafts/wilkinson2007.6-triplet-strict-consensus/) (2007) | Four distinct binary inputs on six taxa have a unique triplet-fit optimum of 40; every other binary topology scores at most 39. Its strict consensus contains a triple contradicted by every input. Structural certificates, contractions, replication, and perturbation bounds strengthen the example. | A draft counterexample to the stated consensus conjecture, not a statistical inconsistency result. No minimum-size claim. |
| 2 | [allman2013.2](../../drafts/allman2013.2-transversal-star/) (2013) | An exact O(M n²) arithmetic-operation algorithm averages STAR after all one-individual-per-species prunings without enumerating them. It handles independent nonuniform choices, improves all linear-contrast mean-square risks over random pruning, and cannot be replaced by a scalar correction. | Full species coverage and observed rooted binary gene trees. The MSC interpretation uses credited sampling consistency and the published STAR theorem. General error-aware or optimal locus weighting remains open. |
| 3 | [rhodes2020.3](../../drafts/rhodes2020.3-confidence-qds-rigidity/) (2020) | Universal additive metrization by direct weighted QDS counts forces all four-subset weights to agree. A six-taxon all-correct-quartet example forces a wrong NJ first merge exactly when one weight ratio exceeds 7, even after scaling weights into (0,1]. | Fixed weights on four-subsets. Calibrated, nonlinear, and topology-dependent weighting are not ruled out; the broader design problem remains open. |

The 2007 problem was tackled first because a small, globally certified
counterexample can settle a specific long-standing assertion. The STAR
track supplies a usable estimator and implementation. The QDS track settles
a whole class of natural weighting proposals with an unbounded-taxon proof.

## Literature correction and parked routes

The initial consensus search targeted the quartet Pareto questions
`wilkinson2007.4` and `.7`. A seven-taxon computational example was found,
but the literature audit located **Lafond and Scornavacca (2017), Theorem 14
and Appendix B.2**, which already gives a unique quartet optimum rejecting
a unanimous input quartet. The starred co-Pareto/sub-Pareto failure follows
as well. The catalogue now credits this published resolution:
[CPM paper](https://doi.org/10.4230/LIPIcs.CPM.2017.28),
[journal version](https://doi.org/10.1016/j.tcs.2018.10.005).
The independently found quartet example is retained only as a credited,
parked refinement in the triplet package. The agent then switched to the
remaining starred rooted-triplet conjecture.

The quartet agent also screened older trusted-quartet insertion questions,
including `willson1999.1`; existing O(n log n) insertion literature made a
new claim premature. A hybrid consistency route needed a substantially more
developed stochastic model and was parked without a theorem claim. The
direct confidence-weighting obstruction provided a concrete, complete route.

The STAR track considered scalar locus corrections before moving to exact
pruning and remetrization. Its scalar obstruction is a per-tree equality
impossibility, not a blanket inconsistency theorem for every weighting rule.
Existing full-tree STAR/USTAR averaging and conditional-averaging theory are
credited in the paper.

Targeted source searches did not locate earlier statements of the new
triplet or confidence-rigidity results. This is a search outcome, not a
certification of novelty; specialist review remains appropriate.

## Existing work excluded from new claims

- PR 19: the tied unstarred triplet unanimity counterexample and its
  fixed-response-channel/DISTIQUE work notes. The new triplet package
  credits its binary-tree model and additive split-bound proof pattern.
- PR 13: normalized MDC and the five-taxon caterpillar clade ideal.
- PR 25: exchangeable-clade bounds, birth-death diversity, and unrooted
  deep-coalescence reconciliation.
- PR 8: passive quartet-sampling lower bounds, nonreversible log-det, and
  SVD separation.
- PR 10: the unbounded BUILD approximation ratio.
- PR 21: duplication/loss and PLR questions.

## Verification and submission boundary

The Lean deliverables are **source-reviewed drafts, without compilation**.
No Lean elaboration, kernel validation, executed axiom audit, NanoDa or
Comparator acceptance, human review, or Palomar acceptance is claimed.
The proof libraries and Solutions contain no admitted proofs or custom
axioms. Deliberate placeholders occur only in independent Challenges, which
import the canonical theorem-free definitions. Each paper maps its numbered
results to Lean declarations and states external background separately.

Completed independent exact checks:

- **Triplet:** support data, all 729 ordered disjoint leaf splits, five
  bound tables, all 945 binary topologies, 16 contractions, and a separately
  implemented enumeration of all 2,752 rooted phylogenetic trees including
  multifurcations. Unique optimum 40; next score 39; proper witness
  contractions score at most 38.
- **STAR:** literal pruning versus the formula on 2,118 gene trees across
  six sampling profiles, 210 nonuniform-weight cases, 1,089 zero-factor
  vectors, 40 exact contrast-risk decompositions, and the scalar obstruction.
- **QDS:** 123 binary-tree metrizations, 160 local switches through twelve
  taxa, exact switch-matrix ranks 4 and 14 on five and six taxa, and every
  coefficient of the fifteen symbolic NJ scores. Parent independently
  recomputed the NJ table.

Source checks compare every Challenge/Solution target, inspect the import
boundary, reject proof holes in Solutions, and validate the registry metadata
against its official v0.4 schema. PDF manuscripts are rendered and visually
checked. Each package includes a source manifest and a submission archive;
the project path is its `lean/` directory. The package README records the
remaining build, axiom-audit, and Comparator commands. Nothing has been
submitted to Palomar externally.

The catalogue marks the triplet conjecture **claimed**, and the broader STAR
and QDS questions **partial**. The draft index uses **Draft** for all three
to avoid conflating source review with kernel verification.
