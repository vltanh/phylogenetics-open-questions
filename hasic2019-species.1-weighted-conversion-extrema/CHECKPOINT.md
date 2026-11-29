# Remaining weighted-reconciliation work

## Established in this directory

For arbitrary binary species-tree shape and its doubled-leaf gene tree, all nonnegative weights have exact optimum `min(md,d+mc)`, with a linear-size output history. The lower bound quantifies over every finite completion. Every discount `c<d` yields a counterexample to LCA completion; the failure can have an unbounded approximation ratio across strictly positive weight triples.

## Candidate broader cone: not established by this package

A possible next result is that for **arbitrary** gene trees, an LCA completion is optimal whenever `c>=d`, with `l>=0` arbitrary. The original unit-cost proof suggests the following route:

1. Remove a lowest hidden duplication. If unpaired, prune a lost child. Removing a paired loss changes its external donor from cost `c` to `d`, which is non-increasing under `c>=d`. If the hidden duplication is paired, reroute its lost child at the paired loss, remove the duplication/loss pair, and check the self-descendant edge case separately.
2. Lower a lowest original gene node still above its LCA. For an unpaired duplication, retain one complementary extinct subtree and remove the other. For a paired duplication, extend its paired loss through the species split and transport the pairing to the lowered event.
3. At the LCA map, turn a still-duplicated original speciation into a speciation by rerouting its two complementary extinct subtrees.

The event-cost changes appear nonpositive, but a complete primitive-tree proof of all rewrites and the original-model equivalence is not provided here. This is **not** a theorem of the paper, not a formal assumption, and not a submitted target. The doubled-tree obstruction shows that no universal cone extending to any `c<d` can have the same LCA-completion conclusion, regardless of the loss cost.

## Conditional completion recurrence

If a fixed minimal reconciliation has duplication capacities `D_s` and native loss roots `L_s`, and hidden duplications are absent, a weighted loss-forest dynamic program is available. Let `F_s(k)` be the minimum cost below species cell `s` with `k` incoming lost lineages. Set `K=k+L_s`. Choose `t` lineages to stop, propagate `K-t` into each child, and use local cost

`d D_s + l t - max(0,d+l-c) min(D_s,t)`.

At a species leaf all lineages must stop. There are at most `H=sum L_s` lineages at any cell, giving `O(|S| H^2)` transitions. This recurrence is a proposed ingredient for the broader normal-form theorem, not a result needed by the present exact family.

## Further possible strengthening

For a gene tree obtained by replacing each species leaf with an arbitrary clonal subtree, a copy-count dynamic program may allow arbitrary terminal multiplicities. A proof must show that moving original gene speciations and duplications cannot beat the proposed copy-flow representation; merely optimizing the representation would not settle the source question. That bridge remains unproved here.

The unrestricted weighted optimization problem, a hardness classification and all-optimum enumeration remain open in this work. Do not mark the catalogue question solved from this package.
