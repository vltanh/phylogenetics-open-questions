# Selection and research record

## Why this question first

`nanuq.3` was posed in 2019, earlier than the available 2023–2026 tree-of-blobs inference
questions. It identifies a practical statistical issue: quartets extracted from the same gene
tree cannot be treated as independent tests. A finite exact solution can avoid estimating a
high-dimensional network-dependent covariance structure. The question has no associated
package in the inspected `main` catalogue or tree-of-blobs PRs #15, #38 and #49.

## Source audit and direction

The original NANUQ discussion explicitly raises dependence among tests of empirical quartet
counts. Cai and Ané (2021) already correct dependence for a different target, the global fit of
a specified candidate network. Wang and Ramdas (2022) already give the general arbitrary-
dependence e-BH theorem. This package claims neither invention.

The retained route specializes predictable betting to the full three-axis cut-CF null. It
provides exact finite guarantees for non-cut decisions, a practical count implementation, and
an explicit explanation of why the axes must be accumulated separately before taking their
minimum. It is marked partial pending novelty review and practical power assessment.

## Routes stopped or narrowed

| Route | Established | Reason to stop or narrow |
| --- | --- | --- |
| Bonferroni-only replacement | Valid marginal tests can always be combined conservatively. | Generic repackaging would add little to the original question. |
| Candidate-network simulation | Cai–Ané already calibrates dependent global goodness-of-fit statistics. | Existing published method; not a new result here. |
| Single universal one-locus factor | Exact characterization: every universally valid factor is at most one pointwise. | The null contains all simplex vertices. Accumulate component-specific capitals instead. |
| Within-locus adaptive reveals | Perfectly dependent coordinates give expected factor `1+b/2`. | Plan queries using previous whole loci. |
| FDR propagation through blob closure | Initial FDR alone does not control final graph errors. | Supply a separate false-seed familywise bound; leave pipeline correctness/power open. |

## Remaining work

1. Run Lean, the axiom audit, Comparator and NanoDa on the pinned project; fix source-level issues
   uncovered by execution. No such execution is claimed.
2. Independent human review and a broader publication-priority check of the specific composite-
   null implementation.
3. Quantitative power and choice of mixture/predictable bets under biologically relevant CFs;
   no optimality or uniform sample-complexity theorem is claimed.
4. Whole-pipeline consistency and reconstruction error accounting, including closure amplification.
5. Gene-tree uncertainty, informative missingness and arbitrary across-locus dependence when the
   conditional equality-axis condition does not hold.

The package should not change the catalogue to “solved” solely on the strength of these
source-reviewed finite statements.
