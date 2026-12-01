# One-sided infinity-norm additive fitting

Question: is minimum-increment fitting of an additive tree under L∞ polynomial-time solvable? The manuscript gives a direct strong NP-completeness reduction with budget 4 and a promise gap 49/12 (hardness factor <49/48). All input entries are bounded integers, tree edges are nonnegative, and the matrix is completely specified. The witness matrix is the same as in #500 and #519, where stronger numerical gaps are established. This variant also gives positive-input and positive-edge perturbations and derives a one-sided approximation from symmetric fitting by bisection. [Earlier direct reduction](../farach1995.1-one-sided-hardness-pr-500/README.md), [midpoint proof](../farach1995.1-min-increment-hardness/README.md).

* [Draft paper](docs/paper.md)
* [Research record](RESEARCH.md)
* [Lean core soundness proof](lean/OneSided/Main.lean) and [complete star witness table](lean/OneSided/Witness.lean)
* [Palomar challenge](lean/palomar/OneSided/Challenge.lean) and [solution](lean/palomar/OneSided/Solution.lean)
* [Independent finite witness checker](checks/verify.py)

The pinned Lean build and local axiom audits passed for all eight formal targets. Lean formalizes the full constructive pair-interval table, the quantitative soundness lemmas and scalar interval/violation lemmas for the approximation arguments. Graph realization of star coordinates, NP membership and the external approximation algorithm are prose or cited arguments. The exact checker passed 2,250,192 pair-interval comparisons, with the checked file matching remote blob f4f98036ff533808f9285549c0d7059e6682aac5. The metadata validates against schema v0.4. Comparator and NanoDa validation remain pending.

Run `python3 checks/verify.py` for the exact witness checks. In `lean/`, run `lake exe cache get`, `lake build` and `lake env lean scripts/Audit.lean`.
