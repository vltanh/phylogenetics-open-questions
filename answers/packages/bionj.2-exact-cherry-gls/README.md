# Quadratic-time branch-length GLS by BIONJ-style cherry reduction

Research draft for [`bionj.2`](../../../questions/bionj.2.json).
The algorithm uses the BIONJ topology or another supplied unrooted
binary topology. It fits all branch lengths by generalized least
squares for product overlap covariance, simultaneously giving their
marginal variance estimates. Both outputs take quadratic time in
the number of leaves after computing the pairwise distances. Strictly
positive finite true edge lengths give this covariance for binary
symmetric substitution, to first order in the inverse sequence
length. The paper also explains the singularity of the original
first-order BIONJ model and gives a quartet with strict variance gains.

- [Manuscript TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Estimator](checks/cherry_gls.py), [independent rational checker](checks/verify.py)
  and [recorded replay](checks/results.json).
- [Lean covariance and fitting identities](lean/BionjCherryGls)
  and [standalone source archive](palomar-source.zip). Lean covers
  positive definiteness, the cherry-weight optimum, contrast and sum covariances, preservation
  of the kernel under reduction, the fixed design-column covariance
  identity, the scalar pruning rule, invertible chart transport, and the
  quartet variance gain. The manuscript proves separate-block fitting,
  recursive complexity, and the sampling limits.

From this directory, run the implementation and replay with Python 3.10+.

```sh
python3 -B checks/cherry_gls.py checks/example.json
python3 -B checks/verify.py
```

For observed binary sequences the input JSON uses a list of unweighted
edge endpoint pairs under `edges` and a list of `[leaf, "001…"]`
records under `binary_alignment`. Vertex IDs are integers. The
program computes corrected distances and multipliers on that topology.
The reported variances use the asymptotic (1/(4s)) scale. The exact
algebra interface takes `[u, v, rho]` triples under `multipliers`
and `[i, j, distance]` triples under `distances`.
Numbers or fraction strings are accepted. In this interface the
reported variances use the covariance with common scale one.

The fits are unconstrained. The usual four-state JC69 distance has
a different covariance. Its two-class projection to one binary
character fits this family with the corresponding log scale.
