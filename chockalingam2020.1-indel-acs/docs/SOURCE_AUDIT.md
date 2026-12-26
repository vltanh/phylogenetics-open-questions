# Source and selection audit

Audit date: November 29, 2026. This is a scoped primary-source search, not a guarantee of exhaustive novelty.

## Selected question

`chockalingam2020.1` asks for an indel-aware version of the bidirectional approximate ACS heuristic and improved phylogenetic inference. The source paper is [Chockalingam et al., BMC Bioinformatics 21(Suppl 6):404 (2020)](https://doi.org/10.1186/s12859-020-03738-5); [primary full text](https://pmc.ncbi.nlm.nih.gov/articles/PMC7672814/). Its conclusion identifies varying matched lengths as an obstacle to applying the bidirectional extension idea with insertions and deletions.

The original [adyar-rs implementation](https://github.com/srirampc/adyar-rs/blob/2a27fecdf1bee4971c0582895170924258b502d5/src/main.rs), inspected at commit `2a27fecdf1bee4971c0582895170924258b502d5`, has mismatch-only directional loops that advance source and target coordinates together. A current all-state GitHub PR search in the question repository found no prior `chockalingam2020` question directory or PR before this branch was started. This is a check of the visible repository state, not a statement about all unpublished work.

## Results already known and credited

| Primary source | Relevance and boundary |
|---|---|
| [Thankachan, Aluru, Chockalingam and Aluru, RECOMB 2018, pp. 211–224](https://doi.org/10.1007/978-3-319-89929-9_14); [author-institution record](https://stars.library.ucf.edu/scopus2015/9500/) | Exact bounded-edit ACS is already available in `O(n log^k n)` time and linear space for fixed `k`. The present result is a selected-anchor heuristic with exact aggregation of its own feasible intervals. The proceedings year is **2018**, not 2017. |
| [Landau and Vishkin, JCSS 37(1):63–78 (1988)](https://doi.org/10.1016/0022-0000(88)90045-1) and [Journal of Algorithms 10(2):157–169 (1989)](https://doi.org/10.1016/0196-6774(89)90010-2) | Furthest-reaching diagonal bounded-edit extension is classical. The package uses it and does not claim a new recurrence. |
| [Rizzo and Groot Koerkamp, WABI 2026, article 13](https://doi.org/10.4230/LIPIcs.WABI.2026.13); [primary full text](https://drops.dagstuhl.de/storage/00lipics/lipics-vol390-wabi2026/html/LIPIcs.WABI.2026.13/LIPIcs.WABI.2026.13.html) | Their Definition 1 minimizes the cost of a **global** alignment, charging matches not supported by anchors. Here ordinary matching columns cost zero, one local exact anchor is traversed, and the output is the envelope of source intervals. Their global chaining result does not state the local closure theorem used here. |

The claimed contribution is that `k+1` explicit budget-split intervals exactly represent every source subinterval of every feasible alignment through one anchor, and that no smaller interval representation can always suffice. It includes concrete transcript cuts, unequal target endpoints, family aggregation and a practical implementation. No general first-indel-ACS or first-anchored-alignment claim is made. Independent parent review confirmed the distinction from the 2026 chaining objective.

## Earlier candidates screened out

These candidates were not repackaged as new questions:

- `pvtree.3`: the [original PVTree paper](https://doi.org/10.3390/genes10020073) and [author code](https://github.com/xjtu-omics/TreeDM/blob/master/src/PGOneI.cpp) already include pattern-length weighting and explicit overlap handling (`ConsiderWeightDuplicateOverlapPatternVector`). The inspected public repository was at `44c5dfb572200f2a8121a7ee89fb24f6a1cac20a`, dated November 8, 2018. This direction has existing author implementation.
- `kolekar2012.1`: the [original RTD source](https://doi.org/10.1016/j.ympev.2012.07.003) was followed by [RV-Typer (2016)](https://doi.org/10.1371/journal.pone.0149350), which explicitly studies recombinant mosaics and reports failures requiring separate recombination handling. It is not an untouched recombination direction.
- `thankachan2017.1`: existing bounded-edit matching/ACS literature precludes presenting generic edit-aware search as a new algorithm. The selected contribution instead addresses the later paper's particular bidirectional-aggregation problem.

## Remaining scope

The directory's status is **Partial** for the original catalogue question and **Claimed** for the exact interval theorem. Improved tree accuracy, evolutionary calibration and the behavior of sparse anchor selection have not been established. The original authors have not been contacted, and no endorsement or external novelty certification is claimed.
