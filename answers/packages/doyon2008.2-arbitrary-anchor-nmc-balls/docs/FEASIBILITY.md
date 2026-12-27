# Feasibility and source audit

Candidate: `doyon2008.2`, open/unclaimed in the catalogue at round-two commencement.

The [2008 author manuscript](https://www.cecm.sfu.ca/~cchauve/Publications/RCG08b.pdf), Section 6, explicitly distinguishes the existing exploration rooted at the most parsimonious reconciliation from the requested efficient exploration close to an arbitrary supplied reconciliation. Its Theorem 2 already identifies the additive NMC metric with minimum operator-path length. That characterization is prior work, not a new claim here.

The [2009 journal successor](https://www.cecm.sfu.ca/~cchauve/Publications/JCB_RCG08_2.pdf), Sections 4.1–4.2, proves the distance characterization and then restricts its enumeration tree to upward operations from the minimum reconciliation. The [later probabilistic exploration paper](https://www.cecm.sfu.ca/~cchauve/Publications/LIRMM_RR-10002.pdf), Section 2.2, likewise defines distance-truncated subtrees rooted at the minimum reconciliation. Neither inspected source supplies an arbitrary-anchor ball enumeration algorithm.

The alternative `wu2011.1` is not the target. [Wu and Zhang (2011)](https://link.springer.com/article/10.1186/1471-2105-12-S9-S7) already give O(number of gene vertices × number of output maps) enumeration time. That matches the explicit output size; their further question concerns avoiding boundary visits and improving their succinct exploration. A generic polynomial-delay algorithm would not settle that stronger intention.

Result: exact arbitrary-anchor NMC distance histograms and a productive derivation grammar for listing all maps in a ball without constructing complete maps outside the ball. The implementation has polynomial preprocessing and working space, with linear delay when printing full maps as cell indices. These are standard dynamic-programming/enumeration tools; novelty is assessed only for this concrete arbitrary-anchor target, and this search is not an exhaustive proof of novelty. Uniform sampling and adjacent-output NMC traversal are not claimed.

**Verified scope:** all nine core Lean modules compiled, including exact coefficients, ball counts, the structural bound, productive decomposition, and soundness/completeness/uniqueness of explicit recursive traces. The original graph-distance characterization is cited prior work, outside the formalized theorem list. Runtime analysis and the Python executable are independently analyzed/checked, not Lean-verified. Every anchor in four small spaces was checked against shortest NMC-graph paths; 147 ball queries agreed exactly and produced no duplicate maps.

The original forced-duplication distinction is retained: a nonroot coordinate's chain excludes its LCA vertex when one child has the same LCA. Root and leaf coordinates are fixed in the full original-model query. The root is the LCA vertex, with no ancestral stem. Equal gene-subtree values do not merge positions: each recursive call carries its own restricted anchor.

The enumeration order follows productive grammar choices, not successive single NMC edits. This supplies exact arbitrary-anchor neighborhood listing; it does not claim the stronger constant-amortized edit-sequence traversal.
