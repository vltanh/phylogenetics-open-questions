# Allowed splits for incomplete supertrees from local attachment constraints

A partial answer to [warnow2018.3](../../../questions/warnow2018.3.json) and its [related formulation](../../../questions/warnow2019.5.json). The [paper](docs/paper.pdf) and [TeX source](docs/paper.tex) describe a construction of allowed splits for constrained FastRFS and ASTRAL optimization.

A binary backbone on a subset $C$ of the taxa and connected attachment regions define a class of admissible binary extensions. If at most $w$ outside taxa can attach to any one edge, the class has an exact representation using at most $(2|C|-3)(2^{w+1}-1)$ full splits. The bound depends on local overlap. Compatible examples require exponentially many splits in $w$.

When a nonempty collection of binary sources must be displayed, any member can serve as backbone. Single-taxon observations determine connected placement regions. Filtering the generated splits by whole source trees enforces joint constraints, and dynamic programming removes each split that occurs in no feasible tree. Marking productive clusters from the root prunes a nonempty filtered pool $Z$ in $O(|V|\,|Z|^2)$ time using $O(|V|\,|Z|)$ space. The resulting minimum pool is empty exactly when the hard sources are incompatible. The construction runs in $2^{O(w)}$ times a polynomial in the input size. Choosing a largest source bounds $w$ by the number of taxa that source omits.

Other sources can be used for scoring even when they conflict. The optimizer must use the generated splits as its entire search pool. The result gives no general approximation or recovery guarantee for conflicting data. The paper gives complexity barriers to retaining unrestricted optima and leaves empirical performance open.

## Reproduction

From this directory run the graph enumeration checks, then build and audit Lean.

~~~sh
python3 checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
~~~

The [proof map](docs/FORMALIZATION.md) gives the scope of each result and the archive checks. The [proof statements](lean/BackboneSplits/Main.lean) use binary trees represented by laminar split families. They include the exact enumeration, counting bounds, hull obstruction, projection tests, joint constraints, feasibility recurrence and profile construction. The quartet padding argument includes formal coverage and optimum transfer. Complexity arguments, published background, graphical interpretation and the RF reduction are in the paper.

The [source review](RESEARCH.md) places the construction in context. The [source archive](submission.zip) contains the pinned project and [comparator specification](lean/palomar/BackboneSplits/comparator.json). The Challenge provides statement placeholders. The Solution invokes the library proofs. Run `python3 scripts/sync_palomar.py` inside `lean/` to regenerate the wrappers and audit target lists from the library statements.
