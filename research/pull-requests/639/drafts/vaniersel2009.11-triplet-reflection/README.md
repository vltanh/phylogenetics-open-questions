# Exact rooted triplet reflection

Can a phylogenetic network display exactly the prescribed resolutions on every triple? The fixed-level construction of van Iersel and Kelk answers the level-one and level-two questions in `vaniersel2009.11`. This paper gives a finite, constructive recognition criterion without any level bound, a polynomial-space upper bound, and an algorithm parameterized by the number of ambiguous cells. The sharp complexity asked for in `vaniersel2011.6` remains open.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Evidence and formal gaps](docs/REPORT.md) · [Source review](docs/CREDITS.md)

Run `python3 checks/verify.py`. From `checks/`, call `reflection.construct_network(taxa, profile)`, where profile maps sorted three-tuples to sets of permitted outgroups; every listed resolution must be displayed. The result gives the leaf order, root and directed arcs, or `None` on an infeasible input. The implementation uses breadth-first search for witnesses and can be expensive on large ambiguous cores. The decision proof in the paper uses polynomial space.

The standalone Palomar project lies under `lean/`. Its six result targets have explicit unfinished proofs. Lean compilation is deferred.
