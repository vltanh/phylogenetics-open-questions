# Critical census non-reconstruction

For a regular $b$-ary tree and a finite irreducible channel at $b|\lambda_2|^2=1$, the maximum root-conditioned census distance is of order $n^{-1/2}$ at depth $n$. The pairwise Gaussian profile has error $O(\log n/n)$ and covers sparse channels and critical Jordan blocks. A reducible transient-to-absorbing channel can retain census information even below the same spectral threshold.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source question and prior literature](docs/sources.md)
- [Exact finite checks](checks/verify.py) and [independent labelled-tree replay](checks/independent.py)
- [Lean scope and replay](LEAN.md) and [standalone source](palomar-source.zip)

The observation consists of the unlabelled count vector at one level. Elchanan Mossel and Yuval Peres posed the conjecture and supplied the common-support and subtree reduction. Harry Kesten and Bernt P. Stigum developed the multitype central limit theory.
