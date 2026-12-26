# Character-based joining with exact split-distance rankings

The solver returns the best distinct binary topologies at each split distance from a reference. It groups partial topologies by leaf subset, boundary signature and shared split count. Parsimony uses exact weighted Fitch scores. Likelihood maximizes over a finite library of positive stochastic matrices chosen independently for each edge and shared across sites.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exact solver](checks/solver.py), [exhaustive checks](checks/verify.py), and [asymmetric grid oracle](checks/oracle.py)
- [Example](checks/example.json) and [replay output](checks/results.json)
- [Lean correspondence](LEAN.md), [standalone source archive](palomar-source.zip), and [checksum](palomar-source.zip.sha256)

Use Python 3.10 or later and its standard library.

```sh
python3 -B checks/solver.py checks/example.json --width 2
python3 -B checks/solver.py checks/example.json --width 2 --likelihood
python3 -B checks/verify.py
python3 -B checks/oracle.py
```

Rows use `?` for an unknown state. Site weights are nonnegative integers. Specify a reference as a rooted binary tree on the leaves other than taxon 0. Without a reference, every topology is in the same bin. With a reference, the reported full Robinson–Foulds distance is twice Pearson and colleagues' one-sided partition distance.

Use rational strings for exact transition and root probabilities. Taxon 0 is the root of the likelihood model, and the branch annotations in a likelihood realization are zero-based library indices. For parsimony, `--width 1 --parsimony-dominance` enables additional boundary comparisons. The exhaustive chart is intended for small taxon sets.
