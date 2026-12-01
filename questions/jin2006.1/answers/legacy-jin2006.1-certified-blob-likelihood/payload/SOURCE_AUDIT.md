# Selection and source audit

Date: 2026-11-29. Primary question: `jin2006.1`.

## Repository exclusion

The supervising agent inspected main revision
`0960bcc7ac47dc7e28b8be676aaefecac5665507`, all 308 fetched remote refs, and all
286 pull requests then present. No `jin2006.1`, `.2`, or `.3` question directory
or PR was found. Related prior packages were excluded:

- `snir2009.1-uniform-hmm-aggregation`, PR #30: uniform HMM aggregation.
- `flouri2020.5-two-lineage-inheritance`, PR #24: random inheritance laws and moments.

The selected result is about the mixed maximum/sum order in single-site
best-switching network likelihood. It does not rework those two projects.

A pre-push refresh inspected 363 remote refs and all 328 PRs then present,
again finding no prior approach to the selected question. Both audit snapshots
are recorded in `checks/repository_audit.json`.

## Primary sources and decisions

| Source | Location checked | Consequence |
| --- | --- | --- |
| [Jin et al. 2006](https://doi.org/10.1093/bioinformatics/btl452), [author PDF](https://www.cs.rice.edu/~nakhleh/Papers/NetworksML06.pdf) | Section 2.2, Equations (2)-(5), pp. 2606-2607; Section 3 component algorithm; Section 5 future work | Average ancestral likelihood sums states; Equation (5) takes a weighted maximum over switchings. HGT transitions are identity. The component paragraph gives a runtime but no explicit mixed-operation recurrence. |
| [Jin et al. 2007 erratum](https://doi.org/10.1093/bioinformatics/btm075) | Full short erratum | Corrects Figures 4-6 and a caption; no component-message correction appears. |
| [Snir and Tuller 2009, NET-HMM](https://doi.org/10.1142/S021972000900428X), [institutional article record](https://cris.tau.ac.il/en/publications/the-net-hmm-approach-phylogenetic-network-inference-by-combining-/) | Abstract and model description | Already answers the existential site-dependence/HMM development request `jin2006.2`. Recorded as literature resolution, not a new theorem. |
| [Lutteropp et al. 2022, NetRAX](https://doi.org/10.1093/bioinformatics/btac396), [full article](https://pmc.ncbi.nlm.nih.gov/articles/PMC9344847/) | Sections 2.1-2.3 | Important existing practical answer to the broad runtime direction. Shares conditional likelihood vectors of common displayed subtrees. It does not claim the statewise-max recurrence audited here. |
| [Kelk et al. 2019](https://doi.org/10.1007/s00285-018-1282-2), [full article](https://pmc.ncbi.nlm.nih.gov/articles/PMC6437133/) | Introduction, definitions, likelihood hardness discussion | Level-1 likelihood hardness is already known for selecting a common tree for a multi-column alignment. That theorem is not reclaimed. |
| [Mauá and de Campos 2012](https://icml.cc/2012/papers/728.pdf) | Introduction, factor-set propagation and bounds | Generic marginal-MAP noncommutation, sets of feasible factors, and bounded-treewidth approximation are prior art. The exact table repair here is an application of that principle. |

Searches used both search engines and combinations of the original title,
"component-wise", "biconnected", "best tree", "average ancestral", "marginal MAP",
"likelihood", "level-1", and the authors' names. No matching fixed-positive-JC
gall construction and uniform exponential amplification were located. This is a
record of the performed search, not a guarantee that no unindexed prior result exists.

## Selected contribution and limits

The new construction uses genuine positive finite-length JC69 ordinary edges,
the source's instantaneous HGT convention, and its weighted best-tree objective.
Its rational probability table is derived from all hidden-state assignments.
An incoming positive edge makes the relaxation uniformly worse at every boundary
state, allowing unrestricted amplification across a binary scaffold.

The generic correctness criterion and witness-table repair are elementary/classical
tools, included to give an implementer a precise certificate. They are not presented
as independent priority claims. The paper consistently says it disproves the
specified one-message interpretation of the component suggestion. The source's
prose does not identify a unique implementation to refute.

## Parked routes

- Generic bounded-treewidth likelihood and marginal-MAP approximation: existing
  graphical-model algorithms already cover much of this route; no new generic
  FPTAS is claimed.
- Arbitrary random inheritance distributions: closely overlaps the existing
  `flouri2020.5` work and was excluded.
- A full polynomial-time best-tree solver on arbitrary level-1 networks: not
  established. Exponential error of this particular relaxation is not a hardness
  proof for other solvers.

Overall catalogue status: **Partial**.
