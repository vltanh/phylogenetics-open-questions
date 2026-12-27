# Estimating an invariable-site fraction from all-site pairwise distances

The draft addresses [`lockhart1994.4`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/lockhart1994.4.json). The original asks which columns should enter LogDet when some sites cannot vary. [Lockhart et al., Discussion, p. 610 and Table 1](https://doi.org/10.1093/oxfordjournals.molbev.a040136)

In a stationary equal-input model with one global invariable class, all aligned columns estimate the pair matrices. Subtracting the estimated invariant contribution gives corrected additive distances at the population level. The exact fitting algorithm returns all compatible weights in \(O(n^4)\) arithmetic operations, including ambiguous fits. Five taxa are generically sufficient to recover the unknown weight using two cross-row differences and a linear equation for a cherry. Four taxa admit an open set where the same pair matrices fit two different positive binary trees and different weights. For three or more states, the full pair matrices also allow the two classes to have different global compositions.

On four taxa, parsimony-informative filtering cancels the mixture weight from the conditional distribution and makes ordinary LogDet rank the splits by parsimony whenever its determinants are positive. A rational Jukes–Cantor example has all six determinants positive and uniquely favors the wrong split. The draft credits the earlier additive correction, capture–recapture, quartet parsimony inconsistency, and limited-distance ambiguity. The source audit checked Waddell’s §2.7 and §3.5.1. App. A5.1.4 is listed on p. 432 in the table of contents, and its full text could not be checked in the available copy. [Waddell’s thesis](https://hdl.handle.net/10179/4127)

- [Manuscript (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact fitting and checker](checks/verify.py) and [recorded results](checks/results.json). Run `python checks/verify.py` from this directory. The checks include 5,380 comparisons with the direct multiplicative test, 15 five-taxon topologies, 240 perturbations, 60 distinct-composition cases, and all 256 quartet patterns.
- [Lean definitions](lean/InvariantWeight/Defs.lean) and [17 draft theorem statements](lean/InvariantWeight/Main.lean). Each proof body is marked `sorry`. Lean and Comparator compilation were deferred.
- [Standalone Palomar source](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256). Dependencies are pinned to Lean v4.37.0-rc1 and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Lineage-specific compositions, multiple variable rates, and lineage-specific sets of sites free to vary remain open in this treatment.

The-Anh Vu-Le directed the research. OpenAI Codex developed the arguments, performed the primary-source and rational checks, and prepared the manuscript and draft Lean statements.
