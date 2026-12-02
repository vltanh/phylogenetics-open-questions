# Exact blocks for gap-aware posterior multiple alignment

The draft addresses [`probcons.7`](../../../questions/probcons.7.json) using AMAP's weighted match and gap reward and a direct false-match penalty. It gives an exact multirow optimizer whose prefix lattices are confined to independently solvable blocks induced by positive increments and row order. It also gives a certified error bound for thinning weak edges, and an NP-hardness reduction for coherent supplied posteriors on single-residue rows. The result establishes optimum expected score under supplied marginals. Benchmark accuracy and the frequency of small blocks on empirical data remain open.

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact reference implementation and checks](checks/verify.py), run with `python3 checks/verify.py`
- [Draft Lean status](LEAN.md)
- [Standalone Palomar archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

Chuong B. Do and coauthors posed the question. The-Anh Vu-Le directed the work with OpenAI Codex assistance. The paper credits the published pairwise objective, heuristics and hardness source.
