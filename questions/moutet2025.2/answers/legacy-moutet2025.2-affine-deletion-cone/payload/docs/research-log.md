# Research and selection log

Date: 29 November 2026. Catalogue baseline:
0960bcc7ac47dc7e28b8be676aaefecac5665507.

## Screened out: gascuel2010.1

The initial target was the monotonicity conjecture in Gascuel and Steel,
[Inferring ancestral sequences in taxon-rich phylogenies](https://doi.org/10.1016/j.mbs.2010.07.002).
It was excluded before preparing a result package because a primary report
already proves the relevant monotonicity statements:

Heyang Li (Thomas), *Ancestral Reconstruction: Comparing Majority Rule with
Parsimony*, cited as Li (2011) in subsequent literature. The
[Canterbury-hosted report](https://www.canterbury.ac.nz/content/dam/uoc-main-site/documents/pdfs/d-other/Ancestral%20state%20reconstruction.pdf),
Section 2, pages 3–7, Theorems 2.0.2 and 2.0.3, treats the one- and two-initial-lineage
Yule processes for the subcritical parameter range. This is prior work, not a new
result of this package. No new Gascuel–Steel solution is claimed.

## Chosen: moutet2025.2

The catalogue question comes from Moutet, Rivals and Pardi,
[Algorithms to reconstruct past indels: The deletion-only parsimony problem](https://doi.org/10.1371/journal.pcbi.1012585)
(2025), Section 8. The
[primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC12331173/) and its S1
appendix were read. The question asks about affine deletion costs and asymmetric
insertion–deletion costs, beyond the unit-cost deletion-only algorithms.

The source's deletion events cross alignment columns absent at the parent.
Their biological lengths count deleted characters, not the span of the original
alignment. This distinction was retained in the theorem, scan algorithm and
Lean definitions.

The local repository and available PR searches had no existing result directory
or PR for this question. Primary-source searches for the source paper, affine
deletion parsimony and earliest/Dollo optimality did not identify the cone theorem.
This is a screening record, not a proof of novelty or a guarantee that no
overlapping result exists.

## Related work retained in the manuscript

[Chindelevitch, Li, Blais and Blanchette (2006)](https://doi.org/10.1142/S0219720006002168)
introduced indel-parsimony optimization. Their insertion-only result already
permits arbitrary costs; no new insertion-only claim is made here.

[Iglhaut et al., indelMaP (2024)](https://doi.org/10.1093/molbev/msae109) already use
affine gap scoring in applied ancestral reconstruction. The present result
concerns an exact universal optimality guarantee for Moutet et al.'s
deletion-only model, not the introduction of affine indel scoring.

## Route taken and stopping decision

A direct replacement of unit deletion costs by affine edge weights was not
justified: summed deleted-residue length is an ancestral-row penalty. With
common extension slope β on a tree,

    Σ_e β(|A_parent| − |A_child|)
      = β Σ_v (outdegree(v) − indegree(v)) |A_v|.

The root and leaves are fixed by the observations. In a binary tree, each
nonroot internal surplus residue therefore contributes β, while deleting it
early can create at most one additional incoming opening of cost α. This
suggested the threshold β ≥ α.

The completed argument proves the stronger edge-dependent exact decomposition.
The event bound is derived from a six-transition, two-flag scan potential.
The source-reviewed Lean draft includes that actual event proof, the least
feasible completion from leaf reachability, and a genuine observed-tree fork
witness. It does not assume event monotonicity as an unproved premise.

The full threshold and strict-uniqueness equivalences hold uniformly over all
rooted trees of minimum internal degree d. For sharpness, both internal vertices
of the witness have degree d; the root has d−1 outside leaves with row 111.
The middle vertex has d children with both 100 and 001 represented.

Once this characterization, exact algorithm in its region, and all-optima
criterion were established, work stopped on the unresolved general affine
optimization route. No exponential fixed-size enumeration is presented as a
polynomial solution, and no hardness result is inferred from estimator failure.

## What remains open

- Exact polynomial optimization or hardness below the characterized common-cost
  threshold.
- A complete algorithm for all edge-dependent affine costs.
- A complete analogue of the source's all-optima representations outside the cone.
- Asymmetric costs when both insertion and deletion events are permitted.
- Lean compilation, kernel verification, Comparator/NanoDa and a human review.

The source authors have not been contacted. No endorsement or Palomar submission
is claimed.
