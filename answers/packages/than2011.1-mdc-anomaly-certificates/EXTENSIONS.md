# A quantitative obstruction at every size from five onward

Let $C=((a,b),(c,d))$, $S=(C,e)$ and $R=(((a,b),d),(e,c))$. Use the [witness parameters](examples/local.json) from the [article](docs/paper.pdf). Its global improvement and least nearest-neighbor interchange (NNI) gap satisfy

$$
 0<\gamma=\frac{651578183}{60000000000}
 <\eta=\frac{1668441817}{60000000000}<1.
$$

For $n\ge6$ put $k=n-5$ and choose any rooted binary block $K$ of $k+1$ distinct leaves disjoint from $C$. Substitute $K$ for $e$ throughout, denoting the resulting tree by $T_K$. Each of the $k$ internal block edges, including the stem of $K$, has length $-\log q_*$ where

$$
 M_n=\frac{(n-1)(n-2)}{2},\qquad q_*=\frac{\gamma}{4M_n k}.
$$

The other internal branches retain the core parameters.

## Conditioning on the intended mergers

Require the intended pair to coalesce on every block edge. Conditional on success below any edge, it receives exactly two lineages. Hence success has probability $(1-q_*)^k$. Given success, the independent processes in the unchanged populations see a single block lineage. The resulting gene tree has the distribution of $g_K$ for a core gene tree $g$.

Every lifted candidate clade has the same maximal pure-piece count as its original, and each clade inside the block costs zero. The conditional advantage of $R_K$ over $S_K$ is therefore $\gamma$. A rooted NNI at a core clade lifts an original NNI and costs at least $\eta$ more. A rooted NNI replacing a block clade introduces a clade crossing it. Such a clade contains a leaf on either side of the original clade and omits a leaf inside it. Its two included leaves cannot belong to one pure subtree. Its cost increases by at least one, since the replaced clade had cost zero.

## Failure budget

Every gene and candidate tree on $n$ labels has MDC cost between zero and $M_n$. A clade of size $s$ contributes at most $s-1$. The sum of these upper bounds, including the root, is at most $\binom n2$ by induction. At a split of sizes $u,v$ the slack in that induction step is $(u-1)(v-1)$. Removing the root bound subtracts $n-1$.

Let $\delta=1-(1-q_*)^k$. The bound $\delta\le kq_*$ implies $2M_n\delta\le\gamma/2$. The residual law on failure contributes at worst $-M_n$ to either oriented gap. Thus the unconditional improvement and every local gap are at least

$$
 (1-\delta)\gamma-\delta M_n
 \ \ge\ \gamma-2\delta M_n
 \ \ge\ \gamma/2.
$$

[The Lean proof](lean/MDCAnomaly/Persistence.lean) applies to every bounded residual score function. Its hypothesis holds for finite gene-tree distributions by the cost bound. The conditional success calculation gives the biological interpretation of the mixture. The [exact checks](checks/zones.py) compute the full distribution for a cherry replacement and subtract the success contribution to test the residual law.
