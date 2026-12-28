# Mathematical and formal scope

Equation (5) charges the event and both children's losses before choosing the optimal production at each state. The timing optimizer uses all the eligible productions from Algorithm 2.1.1, including those lost by unrestricted minimization. A same-species production can carry a local transfer charge without an incomparable transfer edge in the timing graph. Source Supplement S1.3 cites Vernot's heuristic for loss placement. The executable combines sibling losses at a polytomy when they lie on the same gene edge. Its objective uses those fixed additive costs. [Stolzer et al.](https://doi.org/10.1093/bioinformatics/bts386) · [Vernot et al., §5.1](https://doi.org/10.1089/cmb.2008.0092)

For a fixed ancestral species ranking, the lower and upper transfer ranks are the maximum of its parent ranks and minimum of its endpoint ranks. The local windows and ancestral transfer comparisons express the precedences in §2.2. An inherited maximum keeps exactly the comparisons needed by each descendant transfer, so optimizing child subtrees is independent at a fixed bound. A ranking on the active internal species extends to the full graph. [Manuscript](paper.pdf)

The exhaustive checker independently constructs the timing graph for each traced transfer history. It gives the cyclic classifications and the higher feasible optima. The pinned Notung binary supplies a comparison of unrestricted candidate counts, an observation that temporal checking returns no reconciliation on the two gap fixtures, and scores on feasible transfer and loss controls. [Replay code](../checks/verify.py) · [Notung release](https://amberjack.compbio.cs.cmu.edu/Notung/download.html)

| Manuscript step | Lean declaration |
| --- | --- |
| Lemma 1, four timing comparisons are equivalent to one window inequality | `TemporalDTLI.window_edges` |
| §2, finite acyclicity and existence of a ranking | `TemporalDTLI.acyclic_rank` |
| §2, extension of an active species order | `TemporalDTLI.active_rank_extends` |
| Theorem 1, the inherited bound represents the ancestral inequalities | `TemporalDTLI.incoming_bound_equiv` |

Lean constructs a rank for an acyclic relation by counting strict predecessors. Its active-order extension layers vertices by the latest reachable active ancestor and uses a full ancestral rank within each layer. The manuscript gives the corresponding cycle-contraction argument. The chart productions, additive objective and global minimization are covered by the manuscript and executable checks.

The [axiom audit](../lean/scripts/Audit.lean) uses `propext`, `Classical.choice` and `Quot.sound`. Lean, NanoDa and verified Con-Ron accept the [Comparator](../lean/palomar/TemporalDTLI/comparator.json) exports.
