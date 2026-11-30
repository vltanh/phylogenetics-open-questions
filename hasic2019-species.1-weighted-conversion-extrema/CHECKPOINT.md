# Remaining weighted-reconciliation work

## Established in this directory

The original checkpoint's proposed general cone is now proved from concrete history edits: for arbitrary observed gene topology and all nonnegative real weights, a globally optimal LCA loss extension exists uniformly over valid inputs **if and only if `c >= d`**. The proof simultaneously reduces `(D,L-C,C)`, establishes literal LCA equivalence in both directions and proves global minimum attainment from finite normal event budgets. It covers arbitrary hidden histories and zero weights.

The doubled-leaf family retains its exact unrestricted optimum `min(md,d+mc)` at all weights, with a linear-size optimal output. Every discount `c<d` violates uniform LCA optimality, and approximation gaps are unbounded across positive weight triples.

## Efficient weighted completion: recurrence not yet formalized

The cone theorem reduces general optimization in `c>=d` to loss extensions of the fixed canonical LCA reconciliation. It does **not** assert that the fixed minimum-loss history is optimal: refining an ancestral lost branch can create useful descendant conversion recipients.

For a fixed canonical skeleton with duplication capacities `D_s` and native loss roots `L_s`, consider a forest of extinct speciation trees. Let `F_s(k)` be the minimum cost below species cell `s` with `k` incoming lost lineages. Set `K=k+L_s`; choose `t` lineages to stop and propagate `K-t` into each daughter. The proposed recurrence is

`F_s(k) = d D_s + min_t [ l t - max(0,d+l-c) min(D_s,t) + F_left(K-t) + F_right(K-t) ]`.

At a species leaf all lineages stop. The local saving chooses as many same-cell pairs as beneficial. With `H=sum L_s`, each native extinct tree contributes at most one lineage to any species cell, suggesting an exact state cap `H` and `O(|S| H^2)` transitions.

The outstanding work is to formalize the canonical-skeleton extraction, prove that every normal history induces exactly such a loss forest, prove realization for every recurrence choice with full topology/pairing correspondence, and implement the solver. This recurrence is **not** a numbered paper theorem, formal target, or assumed ingredient of the proved cone. A monotone-slope/convexity speedup is speculative and should be evaluated only after that bridge is complete.

## Outside the cone

When `c<d`, arbitrary observed gene topology may need extra ancestral duplications. The exact doubled family shows why merely optimizing the LCA skeleton cannot solve the general problem. An exact algorithm, hardness classification, or structural normal form for that region remains open in this work.

For species-concordant gene trees with arbitrary clonal leaf multiplicities, a copy-flow dynamic program may be possible. Its essential missing step is a full original-topology normalization theorem; optimizing a restricted representation alone would not answer the source question.

Do not mark the full catalogue question solved from this package. The completed result settles the uniform LCA weight region and an all-weights infinite family, with a fully explicit source proof draft for both.
