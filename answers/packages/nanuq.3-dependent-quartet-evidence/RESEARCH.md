# Selection and research record

## Why this question first

`nanuq.3` was posed in 2019, earlier than the available 2023–2026 tree-of-blobs inference
questions. It identifies a practical statistical issue: quartets extracted from the same gene
tree cannot be treated as independent tests. A finite exact solution can avoid estimating a
high-dimensional network-dependent covariance structure. The question has no associated
package in the inspected `main` catalogue or tree-of-blobs PRs #15, #38 and #49.

## Source audit and direction

The original NANUQ discussion on p. 18 raises dependence among star and
tree-like tests of empirical quartet counts. The finite result here tests
the broader cut-CF null used by TINNiK, including equal axes with a distinct
minority entry. [NANUQ](https://doi.org/10.1186/s13015-019-0159-2)

Cai and Ané calibrate a global goodness-of-fit statistic for a specified
candidate network. [Candidate-network goodness of fit](https://doi.org/10.1093/bioinformatics/btaa863)

Wang and Ramdas established arbitrary-dependence e-BH. Wang, Dandapanthula
and Ramdas established stopped e-BH on a common global filtration and
explained why local-filtration validity can fail at a global stopping
time. The quartet procedure proves validity for the full observed history
directly from a fixed conditional equality axis. [e-BH](https://arxiv.org/abs/2009.02824)
[Stopped e-BH](https://arxiv.org/abs/2502.08539)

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

1. Independent review of the three-axis composite-null implementation.
2. Quantitative power and choice of mixture/predictable bets under biologically relevant CFs;
   no optimality or uniform sample-complexity theorem is claimed.
3. Whole-pipeline consistency and reconstruction error accounting, including closure amplification.
4. Gene-tree uncertainty, informative missingness and arbitrary across-locus dependence when the
   conditional equality-axis condition does not hold.

The result covers finite cut-CF screening and false non-cut seed control. The
separate star-versus-tree test and full network inference remain beyond its scope.
