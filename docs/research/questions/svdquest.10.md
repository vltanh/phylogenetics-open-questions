# Sparse quartet selection for SVDquest

For $m$ allowed nontrivial splits on $n$ taxa, let $k=m-n+3$. If the target is feasible, a decreasing-size scan recovers it from at most $k$ exact quartet probes in $O(mn)$ selection time. This budget is sharp in $k$. A decision-tree recursion finds the minimum worst-case budget for the supplied constraints using at most $3^k$ nonempty candidate families. On a simulated 1,002-taxon JC69 scaffold with 1,024 sites, local witnesses reduced mean error on disputed cherries from 23.6% to 6.0% at the same budget.

The query optimum assumes exact answers and a supplied split pool containing the target. Score margins handle errors and omissions, and a locus bound allows the probes to share data. The scaffold experiment holds the guide structure fixed. Selecting guides and allocating a limited scoring budget to minimize species-tree error under guide misspecification remain open.

[Paper](../../../answers/packages/svdquest.10-split-guided-sparse/docs/paper.pdf) · [Proof map](../../../answers/packages/svdquest.10-split-guided-sparse/docs/REPORT.md)
