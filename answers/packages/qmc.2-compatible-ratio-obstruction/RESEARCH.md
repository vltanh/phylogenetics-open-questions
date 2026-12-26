# Sources and related results

The [catalogue question](../../../questions/qmc.2.json) concerns the optimality and running time of the [Snir and Rao algorithm](https://doi.org/10.1109/TCBB.2008.133).

[Snir and Yuster, §2.2](https://math.haifa.ac.il/raphy/papers/quartets.pdf) describes the graph scores. [Snir and Rao, §2.1.1](https://doi.org/10.1016/j.ympev.2011.06.021) describes the cut search. The manuscript defines the exact optimization and marker recursion explicitly.

The [guarded method for efficient quartet systems](../../../questions/davidson2018.1.json) requires additional structure. The present inputs require only compatibility and thinness. Sampling results such as [Arvanitakis et al.](https://arxiv.org/abs/2604.17461) impose distributional assumptions on the input.

## Scope

The guarantee assumes exact maximization, preservation of every routed record and progress on both sides. It leaves the performance and running time of approximate and randomized implementations open.

Lean proves the six-taxon obstruction, class expansion and Pell bounds in the split model. For the sharp bound it proves the decision inequality, color and sibling identities, variance summation, strictness criterion and parameter estimates. The hierarchy, sampling law, cyclic expansion, recursion and cost analysis are manuscript arguments.
