# Stepwise JC Tree Search with Guarded Structural EM

This draft addresses the construction in [friedman2002.1](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions/friedman2002.1.json) for fully observed four-state JC alignments. A taxon is inserted at the best placement on a prescribed backbone-preserving grid. An arithmetic–geometric mean bound screens some entire split grids. The likelihood guard around each insertion preserves the score on its own taxon set. The augmented alignment has an explicit independent-leaf baseline.

- [Draft paper in PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Python prototype](checks/insertion.py) and [verification script](checks/verify.py)
- [Draft Lean statement map](LEAN.md) and [standalone Palomar source](palomar-source.zip)

The Python entry point is build_tree in checks/insertion.py. It takes an integer-labelled alignment of letters 0 through 3, a taxon order, and a strictly increasing tuple of nonnegative rational pendant transmissions starting at zero. Run the synthetic checks with Python 3.10 or later.

    python checks/verify.py

The finite checks compare screened placement against direct enumeration and include both a likelihood-improving structural rearrangement and a rejected proposal. The prototype compares observed likelihoods using exact rational arithmetic. Its Structural EM proposal ranks expected log scores numerically and enumerates hidden assignments, so the runnable comparison is intended for small synthetic inputs. A fixed positive lower bound on transmission corresponds to finite branch lengths. The exact independent-leaf option uses the stationary boundary instead. The draft gives a lower bound for a positive pendant grid.

Friedman, Ninio, Pe’er and Pupko posed the question. Olsen, Matsuda, Hagstrom and Overbeek developed fastDNAml's sequential likelihood insertion, and Matsen, Kodner and Armbrust documented cached conditional vectors for placement. The-Anh Vu-Le directed this work for Formal Phylogenetics. OpenAI Codex developed the screened construction, wrote the manuscript, ran the checks, and drafted the uncompiled Lean and Palomar files. Whether the method improves practical DNA reconstruction performance over the cited alternatives remains open.
