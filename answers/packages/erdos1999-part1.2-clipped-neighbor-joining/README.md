# Clipped neighbor joining on uniform and Yule–Harding phylogenies

Partial answer to [`erdos1999-part1.2`](../../../questions/erdos1999-part1.2.json). The question concerns sequence-length guarantees for neighbor joining and the Agarwala et al. algorithm on random topologies under the Neyman two-state model. [Original source, §§6.2–6.3, p. 181](https://users.renyi.hu/~elp/Short/ErdosSSW-RSA99.pdf)

With a fixed positive, topology-dependent length assignment, clipped neighbor joining on the original uniform topology law starts with a wrong pair with high probability at every polynomial sequence length. The failure covers a stretched-exponential range. Under the original root-suppressed Yule–Harding law, the same construction gives a lower bound on the polynomial exponent for some fixed branch-length intervals. The Agarwala algorithm with filled distances, sharper clipping thresholds, and independent edge-length assignments remain open.

- [Draft paper PDF](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Original formulation and prior work](docs/SOURCES.md)
- [Draft Lean statements](lean/RandomClippedNJ/Main.lean)
- [Pinned standalone Palomar package](palomar-random-clipped-nj.tar.gz) and [metadata](lean/palomar/RandomClippedNJ/formalization.yaml)
- [Exact small-instance checks](checks/verify.py), run with `python3 checks/verify.py`

The Lean draft has eight unfinished proofs. It represents the finite NJ scores, moment recursion, and stochastic transfer bounds. The tree laws, stochastic coupling, Hoeffding estimates, and conditional topology bounds are manuscript arguments. Lean and Comparator compilation were deferred.

The-Anh Vu-Le directed the work. OpenAI Codex (GPT-6.2) assisted with the manuscript, exact checks, and Lean statements.
