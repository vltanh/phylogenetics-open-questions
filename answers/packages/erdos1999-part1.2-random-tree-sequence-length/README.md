# Sequence-length bounds for two full-distance methods on random phylogenetic trees

Neighbor joining and the single-pivot fit of Agarwala et al. require a full matrix of corrected distances in the procedure analyzed here. Let $k$ denote sequence length. For i.i.d. lengths $X=-\log(1-2p_e)$ in a fixed interval $[a,B]\subset(0,\infty)$, independent of topology, the uniform law gives limiting recovery probability $\mathbb P(\Delta_e<c/(4\sqrt 2\,\mathbb E X))$ when $\log k/\sqrt n\to c$, where $\Delta_e$ is the standard Brownian excursion tree diameter. For root-suppressed Yule–Harding let $\theta$ minimize $(2\mathbb E e^{tX}-1)/t$ over $t>0$ and let $v$ be the minimum. Joint success tends to one exactly when $k(\log n)^{6/\theta}/n^{4v}\to\infty$, and tends to zero if this ratio tends to zero. The worst assignment over fixed positive bounds has the same thresholds with $X=B$.

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Question](../../../questions/erdos1999-part1.2.json) · [Source audit](checks/source-audit.md) · [Lean proof map](LEAN.md)

## Model and scope

Each site has independent edge flips. The methods use all corrected pair distances. A nonpositive observed correlation blocks the logarithm, including a tie between agreements and disagreements. The resulting failure probability is an obstruction even before choosing how to resolve algorithmic ties. It need not apply when missing entries are replaced.

For fixed confidence on Yule–Harding trees, the required length is of order $n^{4v}/(\log n)^{6/\theta}$. The behavior at a fixed multiple of this scale is bounded away from consistency. The paper leaves its exact limiting success probability open.

## Reproduction

Run `python3 -B checks/verify.py` for exact sign, majority and geometry examples and a numerical check of the homogeneous speed. See [LEAN.md](LEAN.md) for the build and verification boundary. The [standalone source archive](palomar-source.zip) contains the paper, checks and Lean project. Run `sha256sum -c palomar-source.zip.sha256` from this directory.
