# [Claimed] farach1995.1 — One-sided infinity-norm additive fitting

Question: is minimum-increment fitting of an additive tree under L∞ polynomial-time solvable? The manuscript gives a direct strong NP-completeness reduction with budget 4 and a promise gap 49/12 (hardness factor <49/48). All input entries are bounded integers, tree edges are nonnegative, and the matrix is completely specified. A positive-entry/positive-branch variant, quadratic-time 6-approximation, and polynomial-time (3+epsilon)-approximation are included.

* [Draft paper](docs/paper.md)
* [Research record](RESEARCH.md)
* [Lean core soundness proof](lean/OneSided/Main.lean) and [complete star witness table](lean/OneSided/Witness.lean)
* [Palomar challenge](lean/palomar/OneSided/Challenge.lean) and [solution](lean/palomar/OneSided/Solution.lean)
* [Independent finite witness checker](checks/verify.py)

Status: **Claimed mathematically**, source-only Lean draft. The draft formalizes the full constructive pair-interval table, the quantitative soundness lemmas and scalar interval/violation lemmas for the approximation arguments. Graph realization of star coordinates, NP membership and the external approximation algorithm are prose or cited arguments. The exact checker passed 2,250,192 pair-interval comparisons, with the checked file matching remote blob f4f98036ff533808f9285549c0d7059e6682aac5. No compilation, kernel, Comparator or NanoDa validation has been performed. Palomar layout follows the reference; submission needs those checks. No claim of novelty beyond the documented search.

Run `python3 checks/verify.py` for finite completeness checks, and then from `lean/` run `lake exe cache get; lake build; lake env lean scripts/Audit.lean; lake env lake comparator --config=palomar/OneSided/comparator.json` after installing the repository's Comparator tooling. 
