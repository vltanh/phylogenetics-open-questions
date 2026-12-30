# Small cuts and exact perfect phylogeny haplotyping

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Research context](RESEARCH.md) · [Lean targets](lean/palomar/HaplotypeCuts/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Local checks](SUBMISSION.md)

For $n>0$ distinct nontrivial genotypes with at most $\ell$ heterozygotes per column, every resolution by $q$ haplotypes satisfies

$$
2n\le(\ell+1)(q-1),\qquad q\ge\left\lceil\frac{2n}{\ell+1}\right\rceil+1.
$$

This answers [vaniersel2008.10](../../../questions/vaniersel2008.10.json). The coordinate cuts of a resolution graph separate every pair of vertices. Their capacities give the [lower bound](lean/HaplotypeCuts/Main.lean) for arbitrary compatibility graphs. Every resolution using only selected endpoints has size strictly below $(\ell+1)$ times optimum.

## Algorithms

[Ordinary parsimony](lean/HaplotypeCuts/Mixed.lean) uses the haplotypes forced by trivial rows, then [greedily pairs](lean/HaplotypeCuts/Greedy.lean) the rows that cannot use any forced endpoint. For $\ell\ge2$, the output size $q$ against any competing size $r>0$ satisfies

$$
4q+(\ell-2)t+2(\ell+1)\le(3\ell+4)r,
$$

where $t$ is the number of forced haplotypes. In particular PH$(*,2)$ has a strict $5/2$ approximation, including mixed inputs.

[Minimum perfect phylogeny haplotyping](lean/HaplotypeCuts/Solve.lean) is solvable exactly in polynomial time when each column has at most two heterozygotes. The algorithm [projects pendant columns](lean/HaplotypeCuts/Strip.lean), computes the [forced resolving pairs](lean/HaplotypeCuts/Parity.lean) of the reduced instance, then minimizes the paid endpoints using [local cost tables](lean/HaplotypeCuts/Tables.lean). It recovers the original haplotypes or rules out every feasible budget. The model uses the unrooted four-gamete condition.

This gives an approximation scheme for MPPH$(*,2)$. The PH$(*,2)$ approximation scheme part of [vaniersel2008.2](../../../questions/vaniersel2008.2.json) remains open. Both procedures accept trivial rows. Remove duplicate observations before applying the guarantees.

## Examples and scope

The [triangle example](checks/example.json) attains the lower bound with five haplotypes. For the rows `02,12,20,21`, [ordinary greedy pairing](checks/matching_example.json) attains the PH optimum four. Every resolution requires all four binary patterns, so the perfect solver rejects this input. The [execution checks](checks/solve.py) compare the Lean outputs to exact enumeration.

The draft is AI reviewed and Lean verified within the [formalization map](docs/FORMALIZATION.md). Lean checks the finite inequalities, the recursive algorithms, the returned haplotypes and infeasibility. The time analysis is mathematical. The formal objective uses the four-gamete characterization directly. The-Anh Vu-Le directed the investigation. Automated assistance included ChatGPT and Codex.

Licensed under [Apache-2.0](../../../LICENSE).
