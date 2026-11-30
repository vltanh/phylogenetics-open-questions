# Network estimation research batch

The catalogue has 614 theoretical questions in its network hub at the starting
revision, `258e4bf`. This batch prioritizes explicit reconstruction formulas and
structural characterizations with a precise mathematical scope. It does not
claim that every historical question still marked open was exhaustively
re-audited.

## Selected questions

| Priority | Question | Package | Mathematical scope |
| --- | --- | --- | --- |
| 1 | `willson2012.1` (2012) | [Multiparent distances](../../drafts/willson2012.1-hybrid-indegree/variants/willson2012.1-multiparent-distance-fibres/) | Complete positive parameter fibres and an exact sampling criterion for star reticulations of arbitrary indegree; a known-probability reconstruction formula valid over an arbitrary upstream distance scaffold. The extension to all normal network topologies remains open. |
| 2 | `allman2024.1` (2024), also advancing `.3` | [Stochastic triangle coordinates](../../drafts/allman2024.1-stochastic-triangle-coordinates/) | Exact six-coordinate stochastic image and complete fibres of the source paper's central-three-cycle polynomial map; an exact rational-input feasibility/reconstruction implementation. This is a local parameterization result, not a complete network inference algorithm. |
| 3 | `teo2025.2` (2025) | [Galled network minors](../../drafts/teo2025.2-galled-network-minors/) | Arbitrarily large clique-minor certificates in binary, temporal, tree-child galled networks whose reticulations have leaf children, both before and after moralization. |

Willson's question was selected first because it is the oldest precise candidate
for which this batch found a useful general calculation. The two newer questions
were selected after screening older algorithm-design prompts: both have a clear
obstacle whose resolution can change the design or interpretation of network
inference methods.

## Scope and prior work

Willson's [2012 theorem](https://doi.org/10.1186/1748-7188-7-13) has hypotheses on
normality, inheritance, and sampled relatives. The star-reticulation sampling
classification does not remove these hypotheses from the general theorem. The
scaffold result makes its known-probability assumption explicit. The packages
also discuss [Xu and Ané's later distance identifiability results](https://arxiv.org/abs/2110.11814).

Allman, Baños, Garrote-Lopez and Rhodes
([2024, Proposition 36 and Section 6](https://doi.org/10.1007/s11538-024-01339-4))
already give a rational description of a generic one-dimensional fibre over
complex numbers. The target here is the exact *stochastic* image, including weak
hybrid-edge boundaries, while retaining all source-model observations. The
formal model starts from their explicit six-observable polynomial map; the
underlying network coalescent process is cited background.

Unbounded treewidth for general tree-child networks is prior work:
[Coronado, Pons and Riera (2024), Proposition 7](https://doi.org/10.1007/s11538-024-01374-1).
The galled-network package addresses the stronger restrictions relevant to
[Teo, Bastide and Ané (2025)](https://doi.org/10.1098/rstb.2023.0310).
The distinction between galled networks and galled trees is essential.

## Older candidates screened or deferred

| Question | Disposition |
| --- | --- |
| `wang2001.1`: constant-factor recombination approximation | No new approximation argument was established; remains a separate research target. |
| `jin2006.2`: dependence among neighboring sites | NET-HMM (Snir et al., 2009) already addresses the proposed modeling direction. No new-theorem claim is made for introducing an HMM. |
| `jin2006.1`, `snir2009.1`: more efficient likelihood algorithms | Broad efficiency prompts; existing graphical-model and factorial-HMM methods must be distinguished from a new guarantee. The batch moved to the precise galled-treewidth question. |
| `bordewich2007-reduction.2`: cluster reduction for multiple trees | Later literature reports failure for four or more trees; this batch did not establish the remaining three-tree case. See [Weller and Zeh (2026)](https://doi.org/10.46298/dmtcs.16446). |
| `li2014.3`: longest minimal-cluster sequence | The exact optimization definition and relationship to later cluster-partitioning algorithms require further source work. No proof or hardness result is claimed. |

## Verification

All three proof libraries and their independent Palomar Challenge/Solution files
were compiled successfully with the pinned, unmodified Lean `v4.37.0-rc1` compiler
and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
Compilation was serialized and invoked directly because concurrent Lake builds
exceeded the workspace's memory budget. This is a native Lean compilation
record, not a claim that a fresh `lake build` completed in this environment.

| Package | Palomar statements | Audited declarations | Independent executable checks |
| --- | ---: | ---: | --- |
| Multiparent distances | 6 | 19 | 36 unique reconstructions, 18 complete-matrix ambiguity constructions, a non-star scaffold, and the paper example; displayed-tree distances independently computed from graph paths |
| Stochastic triangle coordinates | 8 | 17 | 17 exact forward/inverse cases, weak hybrid-edge boundaries, an isolated feasible certificate, three candidate orientations, infeasible inputs, and input validation |
| Galled network minors | 2 | 15 | Full degree, DAG, temporal, galled and branch-set certificates for every size from 1 through 12; unrestricted proofs and exact vertex/leaf/reticulation counts checked in Lean |

All 51 audited declarations depend only on `propext`, `Classical.choice` and
`Quot.sound`. The libraries and Solutions contain no `sorry`, `admit`, custom
axioms, unsafe definitions, or `native_decide` shortcuts. The only proof holes
are the 16 designated statements in the independent Challenges. Challenge
and Solution statements match; the independent model definitions match their
library copies. All three PDFs were compiled, rendered and visually checked.
The Python algorithms and finite graph checks supplement the Lean proofs;
they are not kernel-certified implementations.

The sandboxed Palomar comparator was attempted on the galled-network package.
It read the configuration and resolved dependencies, then failed before the
Challenge build with:

```text
bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted
```

Sandboxing was not disabled. No successful comparator or independent NanoDa
check is claimed for this batch. The packages include the independent inputs,
matching theorem names, permitted-axiom lists, pinned dependencies and v0.4
submission metadata needed to run that check in a supported environment.
Each README gives the normal build, audit, comparator and paper commands.

Catalogue entries distinguish the locally settled stochastic-image question
(`claimed`, pending external review) from the two broader questions receiving
partial answers. The galled result settles unboundedness; its translation from
clique minors to treewidth uses explicitly cited standard graph theory rather
than a formalization of tree decompositions. No external mathematical review or
source-author endorsement is claimed.
