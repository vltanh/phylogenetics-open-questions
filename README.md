# Planarity in galled and tree-based networks

**Claimed** for `moulton2023.1`. Moulton and Wu ask for further results on galled and tree-based networks. Liu, Wu and Yu have since characterized planar, upward, terminal and outerplanar binary galled networks. Our [manuscript](docs/paper.pdf) credits those results and adds the following exact criteria for a family built from an arbitrary simple graph. [Moulton and Wu, Section 6, p. 1296](https://doi.org/10.1109/TCBB.2022.3185670) · [Liu, Wu and Yu, Theorems 3–6 and 8–10](https://arxiv.org/abs/2609.28597)

| Property of the network built from G | Necessary and sufficient property of G |
|---|---|
| Planar or upward planar | Outerplanar |
| Planar after returning every leaf to the original root | Cactus |
| Terminal planar or outerplanar | A disjoint union of paths and isolated vertices |

These networks are temporal, normal, tree-based and galled; multifurcations are allowed. Each positive upward case has an explicit drawing by segments and upper semicircles. A binary temporal normal galled refinement has the cone over the source graph as a minor. Such refinements have unbounded treewidth and genus. At fixed level k, the treewidth bound k+1 applies. A separate private-leaf subdivision sends every rooted network into the temporal normal tree-based class preserving both ordinary and upward planarity. The expansion is terminal (equivalently outer) planar precisely for underlying cactus graphs.

[TeX manuscript](docs/paper.tex) · [Sources and theorem scope](docs/CREDITS.md) · [Checks and formal status](docs/REPORT.md) · [Palomar project](lean/palomar/GalledPlanarity/formalization.yaml)

## Construct and draw the networks

```sh
python algorithm/galled.py algorithm/example.json --drawing --binary
python checks/verify.py
```

The script uses NetworkX. A graph input gives `n` and simple undirected edges between consecutive integer identifiers starting at zero. Output includes the network arcs and labelled leaves, a temporal assignment, all five predicates and, when requested, a binary refinement with its own times. The optional upward drawing gives rational coordinates and a diameter per upper semicircle; its top point is the edge reticulation and each of the two directed parent arms rises from an endpoint. The remaining arcs are segments. To pad an existing network use `--pad` with a JSON object containing `root`, `arcs` and `leaves`.
