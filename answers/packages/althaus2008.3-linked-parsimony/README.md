# Exact linked-site parsimony with arbitrary mutation costs

[Paper](docs/paper.pdf) · [Source](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Model and sources](RESEARCH_LOG.md) · [Verification](SUBMISSION.md)

The model of [Althaus and Naujoks](https://doi.org/10.1007/978-3-540-68552-4_21) charges mutations on selected arcs and changes of parental origin between adjacent sites. The reconstruction algorithm for `althaus2008.1` and `althaus2008.3` optimizes both for any prescribed reticulation count and nonnegative rational mutation matrix. The matrix may be asymmetric, may violate the triangle inequality and may have a positive diagonal.

For a fixed binary network with \(N\) vertices, \(r\) reticulations, \(q\) states and \(L\) sites, [the evaluator](checks/linked_parsimony.py) returns ancestral states and a switching history in \(O(L2^r(Nq^2+r))\) arithmetic operations. It includes unary vertices and free sinks of switched trees. The global algorithm enumerates ordered binary topologies and can take exponential time.

## Choice of topology

* `reconstruct` scores arcs directly. The inputs are the taxon count, reticulation count, ordered columns, cost matrix and switch penalty. Each column contains a nonempty set of permitted states for each taxon.
* `reconstruct_subdivisions` uses directed shortest paths and realizes them on a common expansion for a nonnegative matrix with zero diagonal.
* [`solve_lengths`](checks/shared_lengths.py) allows arbitrary nonnegative diagonals. Supply a matrix per site. A shared length on each edge couples the sites. A finite bound and a dominance test limit the candidate lengths. The returned graph and labels include every inserted vertex.

For example, run the following from `checks/` with Python 3.10 or later.

```python
from fractions import Fraction
from shared_lengths import solve_lengths

flip = [[1, 0], [0, 1]]
sites = [[{0}, {0}], [{0}, {1}]]
tree = solve_lengths(2, 0, sites, [flip, flip])
network = solve_lengths(2, 1, sites, [flip, flip], Fraction(1, 2))
assert tree["score"] == 1
assert network["score"] == Fraction(1, 2)
```

On the tree, zero mutation cost would force the same leaf parity at both sites. The network can switch parents once and pay no mutations. The [checks](checks/verify.py) compare direct vertex assignments, dense transitions, unpruned topology enumeration and literal subdivisions.
