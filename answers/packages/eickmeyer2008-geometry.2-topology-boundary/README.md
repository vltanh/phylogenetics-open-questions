# Distance to a change in neighbor-joining topology

**Partial.** Eickmeyer and Yoshida ask for an efficient distance to the boundary of the neighbor-joining region of an unrooted tree. The radius in this package uses one Euclidean coordinate per unordered taxon pair and allows every merge order that produces the same tree.

The exact algorithm projects only prefixes ending in their first incompatible join and can return a valid lower and upper bound during its search. A separate polynomial algorithm certifies whole blocks of disjoint cherries in any order. It approximates the squared radius of a sufficient block region to relative error at most the requested tolerance. When the last quartet boundary is closer than the earlier block certificates, it computes the exact whole-topology radius.

On an eight-taxon example the four eligible cherries tie. Every individual execution cone has radius zero at this input, and the full topology radius is exactly two. A polynomial-time relative approximation for the full radius on arbitrary input remains open.

- [Draft paper](docs/paper.pdf) and [source](docs/paper.tex)
- [Rational algorithms and command line](checks/nj_boundary.py) and [verification suite](checks/verify.py)
- [Verification record and formal coverage](docs/VERIFICATION.md)
- [Lean source](lean/NJBoundary/Results.lean) and [Palomar package](lean/palomar/NJBoundary/formalization.yaml)

The following command checks four taxa with a unit internal edge. Supply distances in lexicographic unordered-pair order. String fractions are accepted. The output gives exact rational lower and upper bounds on the squared topology radius.

```sh
python3 checks/nj_boundary.py 4 '[0,1,1,1,1,0]'
python3 -B checks/verify.py
```

The default uses a schedule built from disjoint joins on one NJ trace. An optional `--prefix-budget N` runs up to N exact prefix expansions to tighten the interval. The dependency-free exact projection engine enumerates active constraints and is intended for small instances. The proof permits a general convex quadratic programming solver. The [formal coverage table](docs/VERIFICATION.md) distinguishes the Lean inequalities from the geometric construction and implementation.

[Original paper](https://doi.org/10.1007/978-3-540-85101-1_7) · [Catalogue question](https://github.com/vltanh/phylogenetics-open-questions/tree/main/questions/eickmeyer2008-geometry.2) · [Lai's thesis on ordered cones](https://thesis.lib.ncku.edu.tw/thesis/detail/e889eae1eef77a6dbe54d311d1d6a616/)
