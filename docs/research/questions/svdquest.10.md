# Split-guided sparse quartet queries for SVDquest

For $m$ allowed nontrivial splits on $n$ taxa, let $k=m-n+3$. If the target is feasible, a decreasing-size scan recovers it from at most $k$ exact quartet probes in $O(mn)$ selection time. This budget is sharp in $k$. A decision-tree recursion finds the minimum worst-case budget for the supplied constraints using at most $3^k$ nonempty candidate families. On a simulated 1,002-taxon JC69 scaffold with 1,024 sites, local witnesses reduced mean error on disputed cherries from 23.6% to 6.0% at the same budget. With at most $e$ wrong answers and $z$ erasures, $k(e+1)+e+z$ adaptive probes suffice when $2e+z+1 \le n-3$. On the independent-cherry instances this budget is exact, and a fixed list requires $k(2e+z+1)$ probes. Outside this range even the complete quartet table can be ambiguous.

The split pool must contain the target. The synthetic scaffold fixes the guide structure. Guide selection and optimal allocation under guide errors and a limited quartet budget remain open.

[Paper](../../../answers/packages/svdquest.10-split-guided-sparse/docs/paper.pdf) · [Proof map](../../../answers/packages/svdquest.10-split-guided-sparse/docs/REPORT.md)
