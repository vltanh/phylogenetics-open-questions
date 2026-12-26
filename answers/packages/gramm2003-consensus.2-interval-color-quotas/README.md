# Coloring compressed type graphs with interval quotas

The manuscript gives an exact aggregate ILP for graphs with binary type multiplicities, multiple color templates and overlapping interval quotas. The variable count depends on the number of types and templates. The cyclic decoder returns runs of equal row vectors. With two independent types forming a complete bipartite graph, an unrestricted list of exact color sizes realizes Subset Sum. [Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex)

The bounded-variable approach is also used for Dodgson score and equitable coloring. [Bartholdi, Tovey and Trick, Eq. (3.1)](https://doi.org/10.1007/BF00303169) · [Cordasco, Gargano and Rescigno, Theorem 4](https://arxiv.org/abs/2001.08122)

Install `z3-solver` and run `python color_quotas.py < instance.json`. Type indices are zero-based. A quota lists the endpoints of a half-open interval in the template’s type order and its inclusive lower and upper bounds.

```json
{"sizes":[2,4],"cliques":[0],"edges":[],"templates":[{"colors":2,"order":[0,1],"quotas":[[0,2,3,3]]}]}
```

The output gives each occupied template and support and the multiplicity and type counts of each run. `validate(instance, blocks)` checks a certificate without invoking Z3. `python -B checks/verify.py` runs the executable checks.

The Lean Solution verifies exact column totals, floor-or-ceiling counts on every interval, and the bound on distinct cyclic row vectors. Run `lake build` and `lake env lean scripts/Audit.lean` from `lean/`. The aggregate-coloring equivalence and the bipartite Subset Sum reduction are in the manuscript and stated in `ColorQuotas.OpenGoals`. [Comparator configuration](lean/palomar/ColorQuotas/comparator.json)
