# Symmetric linear model invariants for equal input on any leaf set

[Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources](docs/SOURCE_AUDIT.md) · [Formalization](docs/FORMALIZATION.md) · [Local checks](SUBMISSION.md)

**Claimed** for [casanellas2017.2](../../../questions/casanellas2017.2.json). For every finite leaf set and fixed stationary distribution, the rows of a symmetric projection generate all homogeneous linear equal-input model invariants. Repeated frequencies and the uniform distribution are allowed.

Each entry depends on the joint count table of the two patterns. The [orbit algorithm](checks/orbits.py) evaluates a row by aggregating a product of Touchard polynomials. Its arithmetic operation count is polynomial in the number of leaves for fixed alphabet size. The degree grows with the alphabet.

## Using the equations

```sh
python3 -B checks/orbits.py checks/entry.json
python3 -B checks/orbits.py checks/sites.json
python3 -B checks/invariants.py checks/demo.json
```

In [entry.json](checks/entry.json), `pi` gives exact frequencies and `x,y` give site patterns in a common leaf order, using state indices from zero. The output includes the joint counts and the coefficient of pattern `y` in equation `x`. In [sites.json](checks/sites.json), `sites` lists observations. For independent sites with a common law and fixed frequencies the pair average estimates squared distance to the model span without bias. A sample average can be negative. The score supplies no significance threshold.

For one more leaf than states and positive nonuniform frequencies, [invariants.py](checks/invariants.py) reconstructs partition coefficients by a contrast and triangular recursion. Frequencies and lexicographically ordered pattern probabilities appear in [demo.json](checks/demo.json). All partition columns are independent in this regime. The [exact minor](checks/rank52_certificate.json) illustrates the rank for DNA.

Zero residual tests membership in the linear span. A span element may have signed coefficients and need not be a stochastic mixture or fit any particular tree.

The mathematical review is AI assisted. Lean, verified Con-Ron and NanoDa check the formal targets. See the [proof map](docs/FORMALIZATION.md) for the boundary between the formal model, mathematical interpretation and numerical checks.
