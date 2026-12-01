# Coloring compressed type graphs with interval quotas

Gramm's question about other fixed-dimensional integer programs has a published answer. Bartholdi, Tovey and Trick bounded the number of Dodgson-score variables by (m\,m!) for (m) candidates in 1989. Cordasco, Gargano and Rescigno give another example on equitable coloring. The new result handles several color templates, binary sizes and overlapping interval quotas. The number of ILP variables depends only on the numbers of vertex types and templates. Its decoder produces a compact certificate. With two vertex types and arbitrarily many exact size requirements the binary-input problem already contains Subset Sum. [Gramm, pp. 156–157](https://d-nb.info/973911271/34) · [Voting, Eq. 3.1](https://doi.org/10.1007/BF00303169) · [Equitable coloring, Theorem 4](https://arxiv.org/abs/2001.08122)

[Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source bridge](docs/sources.md) · [Algorithm](color_quotas.py) · [Lean and Palomar](lean/palomar/ColorQuotas)

Install the Python package `z3-solver` to run the solver. The verification run used Z3 5.4.1. Run `python color_quotas.py < instance.json` with an object like the following. Type indices and quota endpoints are zero-based. Each quota gives a half-open interval in that template's order, followed by its inclusive lower and upper bounds. The example colors a clique type and an independent type which have no edges between them.

```json
{"sizes":[2,4],"cliques":[0],"edges":[],"templates":[{"colors":2,"order":[0,1],"quotas":[[0,2,3,3]]}]}
```

Returned blocks specify the color template, exact support and runs of equal row vectors. Each run gives its multiplicity and the count of vertices of each type per color. `validate(instance, blocks)` checks the compact assignment without invoking Z3. For the proof of FPT use the fixed-dimensional integer programming algorithm cited in the paper.

The command `python checks/verify.py` verified 1,700 residue allocations, 240 labelled graph instances including 62 feasible ones, the complete-bipartite reduction, and a two-run coloring on type sizes above (10^{32}). The PDF was compiled and the Palomar source and metadata checked statically. Five library proof bodies are unfinished. Lean compilation, Comparator and kernel verification were deferred.

The Formal Phylogenetics project supplied the research direction. OpenAI Codex traced the historical results, developed the interval-quota application, wrote the implementation and Lean draft, and ran the reported checks. Published authors are credited for their mathematical results. Independent mathematical and statement-fidelity review remain outstanding.
