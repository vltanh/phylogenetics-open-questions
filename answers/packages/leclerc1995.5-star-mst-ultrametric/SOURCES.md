# Sources and prior-art review

Access date: 2026-11-29. The exact input question is preserved in `question.json`.

1. Bruno Leclerc (1995), **Minimum spanning trees for tree metrics: abridgements and adjustments**, Journal of Classification 12, 207–241. DOI: https://doi.org/10.1007/BF03040856. Publisher page https://link.springer.com/article/10.1007/BF03040856 was read. Its abstract confirms the MST-containing 2n−3-entry representation and fast adjustment method. The supplied catalogue transcribes the least-squares question from the concluding section, p. 234. The complete source text was not independently retrieved.
2. Giovanni Chierchia and Benjamin Perret (2019), **Ultrametric Fitting by Gradient Descent**, NeurIPS 32. Primary PDF: https://proceedings.neurips.cc/paper_files/paper/2019/file/b865367fc4c0845c0682bd466e6ebf4c-Paper.pdf. Read Section 2.1 defining the continuous space, equation (7) defining squared loss, and p. 4 explicitly stating NP-hardness. Reference [40] points to Křivánek (1988). The referenced graph-partition theorem counts changed pairs. The exact reduction is independent of a matching continuous squared-loss hardness premise.
3. Mirko Křivánek and Jaroslav Morávek (1986), **NP-hard problems in hierarchical-tree clustering**, Acta Informatica 23, 311–323. DOI: https://doi.org/10.1007/BF00289116. Publisher summary read at https://link.springer.com/article/10.1007/BF00289116. Full theorem/proof not obtained.
4. William H. E. Day (1987), **Computational complexity of inferring phylogenies from dissimilarity matrices**, Bulletin of Mathematical Biology 49, 461–467. Primary PDF: https://csaws.cs.technion.ac.il/~moran/COURSES/papers/Day87.pdf. Full scanned paper inspected using OCR and page images. Its definition restricts edge lengths to positive half-integers. Therefore its restricted theorem is not treated as, by itself, a proof of unrestricted continuous-L2 hardness.
5. Mirko Křivánek (1988), **The complexity of ultrametric partitions on graphs**, Information Processing Letters 27, 265–270. Primary PDF: https://csaws.cs.technion.ac.il/~moran/COURSES/papers/Kriv88compl.pdf. Its introduction and formulations were read; it concentrates on L1 and L-infinity, and is not independently used to prove continuous L2 hardness here.

## Novelty boundary

The constant-root-distance/ultrametric relationship and classical fitting hardness are known background. The proposed contribution is their exact use for a prescribed equal-spoke MST, including a unique-star strict-metric input normalization and an explicit loss-preserving reduction with recovery. Targeted searches for these constraints did not locate the same statement; that does not establish historical priority. Leclerc's fitting followups on 2-tree abridgements, weighted least-squares fitting, and partial metric extension must be checked in a full novelty review. The draft makes no claim to be the first use of ultrametrics in additive-tree hardness.

## Formal boundary

The numbered new mathematical results concern numerical arrays, four-point inequalities, parent-assignment costs, and exact reductions. The pinned Lean build and the axiom check passed for all 17 numerical targets. Standard graph realization, the elementary parent-orientation interpretation, binary encoding/runtime, and a matching source hardness premise are explicitly outside the Lean proof. No additional axiom encoding any of these claims is added to the Lean library.

## Retrieval references for the coordinating agent

- Leclerc publisher page: `turn459119911view0`.
- Chierchia–Perret primary PDF: `turn475016501view0`.
- Křivánek–Morávek publisher page: `turn377661550view0`.
- Day primary PDF: `turn377661550view1` (page screenshots also available as `turn368493973view0`–`turn368493973view3`).
- Křivánek 1988 primary PDF: `turn362831699view1`.
