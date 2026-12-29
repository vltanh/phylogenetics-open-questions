# Trinet and cluster distance moments for random phylogenetic networks

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

Separate histograms give exact means and variances of the trinet distance, full multiset Robinson–Foulds distance and combined binet and trinet distance. The formulas apply to a uniform relative leaf permutation and to random shape pairs with this conditional label law. They include independent uniform labelled binary level-1 networks. The trinet pair histogram takes cubic work in the number of taxa given the display tables.

The law of the shapes is explicit. For uniform labelled networks, shape masses are proportional to reciprocal automorphism orders. The uniform evaluation enumerates shapes and has no polynomial size guarantee. No particular distribution is inferred for the empirical datasets.

## Exact calculators

Use Python 3.10 or later. The [input example](checks/triangle.json) gives the common taxa and each network's directed edges and leaf labels. Use distinct string vertex identifiers. For trinet and binet calculations supply rooted binary level-1 networks. The RF calculator accepts any rooted acyclic digraph with the labelled vertices as its sinks.

```sh
python3 -B checks/rf_moments.py checks/triangle.json
python3 -B checks/local_moments.py checks/triangle.json
python3 -B checks/local_moments.py checks/triangle.json --arity both
python3 -B checks/uniform.py 3
```

The first commands compare fixed inputs with uniform relative leaf labels. The trinet result on the triangle example has mean `4/3` and variance `8/9`. Use `--arity 2` for binets and `--arity both` for their sum with trinet distance. The uniform calculation draws independent labelled shapes on the specified number of taxa. It returns the labelled population size and the mean and variance of each distance.

Lean verifies the permutation counts, multiset identity, reachability under relabelling, row and pair histograms, marked restrictions, tagged symmetric difference, coincidence inversion and finite mixtures. The paper supplies the graph interpretation of restriction codes, the root decomposition for uniform sampling and the operation bounds.
