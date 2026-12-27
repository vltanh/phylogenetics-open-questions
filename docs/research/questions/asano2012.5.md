# When the hardwired Robinson–Foulds distance separates networks

[Asano et al., Sections 1.1 and 7](https://doi.org/10.1016/j.ins.2012.01.038) use a multiset with an occurrence for every vertex. They ask which restrictions make the distance a metric and how these restrictions relate to evolutionary models. For each class the comparison is modulo isomorphism fixing leaf labels.

## Published classes

[Hellmuth, Schaller and Stadler](https://doi.org/10.1007/s12064-023-00398-w) prove separation within the semi-regular class and within the phylogenetic quasi-binary level-one class. Figure 17 exhibits limits on both the degree and level hypotheses. See the [source comparison](../../../answers/packages/asano2012.5-cluster-identification/README.md).

## Hybrid children and equal times

The definition of tree-child in Asano et al. allows a hybrid to have both a hybrid child and a tree child. If consecutive hybrid events can have the same timestamp, the parent of a hybrid can change while every reachable leaf set stays fixed. The diagram in [Theorem 1](../../../answers/packages/asano2012.5-shortcut-recovery/docs/paper.pdf) gives such a pair. Corollary 1 of [Cardona, Rosselló and Valiente](https://doi.org/10.1109/TCBB.2007.70270) concerns a tree path. Their path multiplicities carry information that a set of reachable leaves loses.

Forbidding arcs between hybrids suffices for separation under the time and tree-child assumptions. A cap of one on hybrid outdegree enforces this restriction. Every larger cap permits a collision. For networks with path-cluster comparability, the [formalization](../../../answers/packages/asano2012.5-shortcut-recovery/README.md) characterizes separation by preservation of shortcut arcs and gives a way to recover shortcuts from the reachability order. The choice of biological model and time resolution remains application dependent.

[Published answer](../../../answers/answer--asano2012.5-cluster-identification.json) · [Draft](../../../answers/answer--asano2012.5-shortcut-recovery.json) · [Lean declaration map](../../../answers/packages/asano2012.5-shortcut-recovery/lean/palomar/RFOrder/formalization.yaml)
