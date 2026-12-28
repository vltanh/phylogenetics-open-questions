# Joint inference of a rooted backbone and reticulation structure by triplet likelihood

The draft jointly optimizes a rooted binary network and a feasible switched backbone at prescribed reticulation count. With independent inheritance, fixed branch lengths and a finite inheritance grid, a recursion on lineage positions evaluates all rooted triplet probabilities in cubic arithmetic time per candidate. Unit-edge score products admit exact polynomial comparison. For an isolated simple gall a subset recurrence optimizes continuous inheritance in the smoothed saturated model.

The general search allows interacting reticulations and arbitrary switching constraints. Its topology enumeration is exponential. Lean verifies the graph assembly criterion, switching reachability, finite optimum, encounter probabilities, inheritance bounds and gall recurrences. The path interpretation, polynomial sign comparison, runtime analysis and finite witness enumeration are manuscript arguments or executable checks. This is an optimization result without a statistical accuracy guarantee.

[Paper](../../../answers/packages/dimple.3-joint-gall-likelihood/docs/paper.pdf) · [Proof map](../../../answers/packages/dimple.3-joint-gall-likelihood/docs/FORMALIZATION.md)
