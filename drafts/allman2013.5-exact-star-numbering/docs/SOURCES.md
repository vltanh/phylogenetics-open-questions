# Source and scope audit

## Original question and relevant primary work

1. Elizabeth S. Allman, James H. Degnan, and John A. Rhodes. *Species tree inference
   by the STAR method and its generalizations*. Journal of Computational Biology
   20(1), 50–61 (2013). [DOI](https://doi.org/10.1089/cmb.2012.0101),
   [author-hosted full text](https://jarhodesuaf.github.io/papers/STARandGeneralizations.pdf).
   The paper supplies the generalized numbering framework, permits UPGMA, proves
   consistency, and raises finite-sample efficiency and bias questions. Its two-locus
   shape-bias example helped identify an exact tractable starting point.

2. James H. Degnan. *Evaluating variations on the STAR algorithm for relative efficiency
   and sample sizes needed to reconstruct species trees*. Pacific Symposium on
   Biocomputing 18, 262–272 (2013).
   [Proceedings full text](https://psb.stanford.edu/psb-online/proceedings/psb13/degnan.pdf).
   This work analyzes distance-contrast means, variances, and normal approximations.
   It explicitly distinguishes contrast optimization from maximizing full-topology
   recovery. The present manuscript addresses the latter quantity exactly in the
   complete two-locus quartet experiment.

3. [Question catalogue](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv),
   entry `allman2013.5`. The selected subproblem concerns the effect of node numberings
   on finite-sample accuracy. The original discussion explicitly permits specific species trees and small samples. The exact four-taxon, two-locus topology comparison meets that request, so the reviewed status is Claimed. Larger families remain extensions.

Primary full texts were inspected during research. This audit records the specific
overlap checks; it does not certify exhaustive literature coverage or priority.

## Contribution and exclusions

The manuscript supplies an exact full-topology calculation, a globally chosen randomized
numbering that improves every positive-branch caterpillar quartet while preserving
balanced accuracy, a profilewise balanced-output identity, uniqueness within the specified
mixture class, impossibility for fixed deterministic alternatives, complete optimality
cells, and an explicit three-locus failure.

The MSC topology probabilities, generalized-STAR consistency, and the general fact that
numbering affects finite-sample behavior are established background. The new proof starts
from a finite branch-event and ancestral-merger construction and checks its standard law.
The underlying continuous-time probability space is not mechanized.

Existing repository work about when clade marginals determine STAR, and exact formulas
for representative sampling, is not repeated. The new result also preserves the total
probability of each output shape profile by profile, so it is **not** a solution of the
separate tree-shape-bias entry `allman2013.1`.

The guarantee is restricted to four taxa, two independent correctly observed rooted
gene trees, and UPGMA with uniform minimum-pair choices at every stage. The mixture's
numbering is drawn once for the whole data set. Endpoints `a=0,1` are weak generalized
numberings; the manuscript distinguishes them from strictly decreasing numberings.
No result for Neighbor Joining, arbitrary loci, larger taxon sets, or estimated
gene-tree error is claimed.

Integration source review, December 1, 2026: the original discussion on p. 60 and Degnan’s primary proceedings paper were read directly. Degnan provides contrast moments, a normal approximation and simulation comparisons; those established ingredients are credited. This review did not verify a published exact whole-topology two-locus theorem matching the present contribution. A Claimed result remains unpublished; kernel validation alone does not make it Solved literature.
