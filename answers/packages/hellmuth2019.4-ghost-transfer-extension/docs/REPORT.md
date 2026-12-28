# Mathematical scope and finite checks

## Source question

[Hellmuth, Huber and Moulton](https://doi.org/10.1007/s00285-019-01414-8), Section 10, ask for a theory accommodating other event types such as horizontal gene transfer. The [manuscript](paper.pdf) addresses the horizontal transfer case with given event labels and transferred edges. The host is an unknown planted species network. The existence criteria cover multifurcations, repeated species and inputs with no transfers.

Definition 1 of the source permits parallel arcs. A simple host is therefore admissible. In Sections 2.1 and 2.2 an arc contributes its head to the separation test, and the union defining the separating vertices allows repeated indices. The paths must use different children of the separating vertex. When there are no transfers the placement rules specialize to Definition 2, including the possibility that comparable duplications share an arc.

The transfer-deleted forest and disjointness conditions follow [Hellmuth](https://doi.org/10.1186/s13015-017-0114-z). The paper calls an input observed when it has a transfer, a pair of children with disjoint vertical supports at each speciation, and disjoint endpoint supports at every transfer. No pairwise condition on all children of a multifurcation is required. For prior species-tree timing and reconstruction results see [Nøjgaard et al.](https://doi.org/10.1186/s13015-018-0121-8) and [Lafond and Hellmuth](https://doi.org/10.1186/s13015-020-00175-0).

## Why the criteria differ

A direct transfer to a species already reached vertically by the donor would put the donor above the recipient. For a transferred internal event the arrival arc can instead enter another component and merge with the donor lineage farther down the network. The [paired construction](../lean/GhostTransfer/ForkTheory.lean) gives each species adjacent hybrids. This allows distinct paths to the same species below a speciation even if that species is the entire vertical support.

In a simple host with terminal hybrids, a last branching vertex reaches different species through its distinct successors. Every branching vertex has such a descendant, possibly itself. Consequently an exact-support speciation must reach different species vertically. The [terminal construction](../lean/GhostTransfer/Criterion.lean) compresses vertices with a common child front and attaches the components to a path of gates. Distinct gate and front pairs prevent collisions of incoming arcs across components. Donor and landing remain distinct even when their components end at the same terminal hybrid.

The [lower bounds](../lean/GhostTransfer/Witness.lean) use distinct entrance arcs to the region reaching just one species. They require exact support. The [grid family](../lean/GhostTransfer/Grid.lean) simultaneously attains the optimum hybrid count and indegree excess. The [ghost completion](../lean/GhostTransfer/Timing.lean) instead preserves all internal events separately and keeps arc identities. It has excess `g + t − s` for `g` gene leaves, `t` transferred edges and `s` species.

Dates increase strictly on every host arc. The recipient component need not start with an event at the transfer date. The landing arc leads to the first recipient image and is open at the transfer date. The results do not prescribe a host, infer event labels, impose simultaneous endpoint dates on hybrid arcs, or solve parsimony for arbitrary inputs.

## Executable checks

The [tests](../checks/verify.py) enumerate ordered binary tree shapes with two through four leaves. Each internal vertex ranges over speciation, duplication and transfer with either child marked. Leaf labels use an alphabet of size at most three and at least two species must occur. A separate decision procedure walks from each leaf towards its component root to compute the support tests. The [constructor](../checks/construct.py) instead computes supports upwards by union over vertical children.

For each applicable model the verifier reconstructs the literal host and incidence subdivision, checks all degrees, dates, separation and ancestry, and compares reachable species with independently recomputed vertical descendants. It tests the bounds against actual indegrees. Further examples include multifurcations, overlapping supports, repeated terminal targets on different components, shared arcs along a vertical path, rejection of malformed trees and a deliberately invalid landing. Grid examples check the row and column witnesses as well as the optimal values. The [recorded results](../checks/verification.json) are compared in memory on every run.

The mathematical theorems rely on the [Lean proofs](FORMALIZATION.md). The source interpretation and Python tests lie outside those proofs. See [verification](../VERIFICATION.md) for reproduction.
