# Sequence length for full-distance methods on random trees

`erdos1999-part1.2` · [Erdős et al., Part I, §6.3](https://users.renyi.hu/~elp/Short/ErdosSSW-RSA99.pdf) · [Question](../../../questions/erdos1999-part1.2.json)

[Part II](https://doi.org/10.1016/S0304-3975(99)00028-6) gives sufficient sequence lengths for neighbor joining and the single-pivot tree fit of Agarwala et al. The [draft](../../../answers/packages/erdos1999-part1.2-random-tree-sequence-length/docs/paper.pdf) studies exact topology recovery when every pair must have a finite logarithmic correction. A tie between agreements and disagreements blocks the correction.

For independent identically distributed lengths $X=-\log(1-2p_e)$ in a fixed compact interval of positive lengths, independent of topology, the uniform law gives a limiting success curve in $\log k/\sqrt n$. Here $k$ is sequence length and $n$ is leaf count. Under the Yule–Harding law the consistency threshold is $n^{4v}/(\log n)^{6/\theta}$, where $\theta$ minimizes $(2\mathbb E e^{tX}-1)/t$ over $t>0$ and $v$ is the minimum. Success tends to one exactly when the ratio of $k$ to this threshold diverges. For a worst assignment in a fixed interval use its largest length in place of $X$.

The [proof map](../../../answers/packages/erdos1999-part1.2-random-tree-sequence-length/LEAN.md) identifies the algorithm and random-tree inputs to the Lean proofs. The bounds on failure from undefined entries depend on the procedure's stopping rule.

## Clipped neighbor joining

The [clipping analysis](../../../answers/packages/erdos1999-part1.2-clipped-neighbor-joining/docs/paper.pdf) gives a separate partial answer for the clipped two-state model. With distances $-\log\max(1-2\widehat p,L^{-a})$ with fixed $a>0$, let internal lengths be $c\in[\lambda,3\lambda]$ for fixed $\lambda>0$. Pendant lengths are $3\lambda$ at cherries and $\lambda$ elsewhere. Every first-join minimizer is a noncherry with probability tending to one on uniform trees when $L\ge C_\lambda\log n$ and $\log L=o(\sqrt n/\log^2 n)$. On root-suppressed Yule–Harding trees this holds for $L=\lceil n^b\rceil$ with $0<b<2c(\alpha+2)$, where $\alpha>2$ solves $\alpha\log(2e/\alpha)=1$.
