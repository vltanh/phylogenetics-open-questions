# Unrooted general Markov site-rate classes

A hidden Markov chain picks a fixed odd number of alternating
conditional transitions on each edge. The construction preserves the
Barry–Hartigan edge marginals and root invariance. The expected
number of latent microstep changes scales with the odd step count. Likelihood
calculation and a local generalized EM step use a supplied topology
and finite depth grid.

Positive product joints can make class emissions identical, so the
hidden chain can be unidentifiable. Relabeling an unobserved vertex can
preserve the observed law while changing the latent microchange
counts. A common factor of the odd exponents can be absorbed into
the baseline when the grid is free.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact rational reference](checks/model.py), [finite replay](checks/verify.py)
  and [derivative and scope checks](checks/check_scope.py)
- [Lean model](lean/BHRate/Defs.lean), [proofs](lean/BHRate/Results.lean),
  [axiom audit](lean/scripts/Audit.lean) and [standalone Palomar source](submission/palomar-submission.tar.gz)

Run the checks with Python 3.10 or later.

~~~sh
python3 -B checks/verify.py
python3 -B checks/check_scope.py
~~~

The reference takes a parent-first tree, positive rational vertex
marginals and matching square edge tables, nonnegative integer
class depths, a positive initial class vector and a positive transition
matrix. Each observation gives one state index or \`None\` per vertex.
The exact reference is intended for small synthetic examples.

Lean verifies the edge identities, expected-count and point-assignment
inequalities, bridge adjoint and auxiliary derivative detailed in the
[formalization map](lean/palomar/BHRate/formalization.yaml).
Tree-wide root invariance, full marginal realization, max-sum and
forward–backward, identifiability examples and the observed-likelihood
argument have manuscript proofs and exact synthetic checks.
