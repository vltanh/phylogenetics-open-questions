# A literature resolution of the logarithmic binary-character conjecture

Chai and Housworth resolved catalogue question `steel2006.2` by constructing a logarithmic number of binary characters for which any given binary phylogeny is the unique maximum-parsimony tree. The question is Conjecture 9.4.3 on page 168 of Steel and Penny. [Original conjecture](https://doi.org/10.1093/acprof:oso/9780199297306.003.0009) · [Published resolution](https://doi.org/10.1007/s11538-010-9579-3)

The companion [manuscript](docs/paper.tex) proves the necessary bound $n-c(T)\le r^k$ for $k$ characters with at most $r$ states on an $n$-leaf tree with $c(T)$ cherries. For binary characters this supplies a matching logarithmic lower bound. The manuscript gives the concrete tree and parsimony arguments and cites the published upper construction.

## Lean verification

| Target | Scope |
| --- | --- |
| `LogCharacters.row_bound` | Counts distinct rows assuming the two swap properties. |
| `LogCharacters.cherry_row_bound` | Applies the count given a separating representative set of size $n-c(T)$. |

Both targets passed the pinned Lean build, axiom audit, and Comparator with the default Lean kernel. The solution uses only `propext`, `Quot.sound`, and `Classical.choice`. The shipped Comparator configuration also enables NanoDa.

Run the static check from this package, then build and run Comparator from its Lean project.

```sh
python3 checks/verify.py
cd lean
lake build
lake comparator --config=palomar/LogCharacters/comparator.json
```
