# Common witnesses for Rogers' J and the symmetry nodes index

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

The [survey](https://doi.org/10.1007/978-3-031-39800-1) asks why the attainable values have the same cardinality. The indices agree on a witness at each attainable value. For $n\ge2$ leaves let $w(n)$ be the binary weight. Both spectra consist of the integers from $w(n)-1$ through $n-2$, excluding $1$ at powers of two with $n\ge4$. This gives $n-w(n)$ values, less one for the exclusion. The spectrum at one leaf is $\{0\}$.

The [constructor](lean/IndexSpectra/AlgorithmDefs.lean) uses leaf attachment, uniform expansion of leaves into cherries and a join at the odd exceptional step. The [specification](lean/IndexSpectra/Count.lean) identifies rejection with an empty solution set and computes the spectrum size for every integer statistic lying pointwise between the indices. [Kersting and Fischer](https://doi.org/10.1016/j.mbs.2021.108690) give the extremal results.

## Executable example

Run the [witness driver](lean/scripts/Witness.lean) from the Lean directory.

```sh
lake build
lake env lean --run scripts/Witness.lean
```

Each output line contains the leaf count, the requested value, the spectrum size and a tree or `none`. A dot represents a leaf and parentheses enclose the two daughters of a fork. For $n=5$ and $k=2$ the output tree is `((..)(.(..)))`. Its root and its three-leaf subtree each contribute one to both indices.

Lean verifies the shape comparison under cherry expansion, structural bounds, exact construction, rejection criterion, intermediate spectra and value count. The implementation uses the standard library and represents unordered trees by allowing swaps at every fork.
