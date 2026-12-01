# Nonunique minimum-weight level-two networks

**Claimed** for `vaniersel2020.7`. A three-taxon matrix of complete path-length multisets has exactly two positive real-weighted realizations, both of total weight 39. Both have the same simple binary topology, with a single three-exit rank-two blob. On that topology one open cube of weights gives a unique realization and another gives two equal-cost realizations. Both cubes have sup-norm radius 1/100. Each taxon count of at least three admits such nonunique positive minima. [Source question, Section 6, p. 29](https://doi.org/10.1016/j.aam.2020.102075)

| Pair | Lengths of its simple paths |
|---|---|
| x,y | 12, 14, 26 |
| x,z | 12, 18, 20, 30 |
| y,z | 8, 20, 22, 30 |

The [paper](docs/paper.pdf) gives the topology-forcing proof and a nine-variable integer-arithmetic certificate covering all real weights. The [TeX source](docs/paper.tex) includes a second two-port family with an unattained positive infimum, a general algorithm for complete rational data and the NP upper bound under explicit multiplicities. [Credits](docs/CREDITS.md) and [verification details](docs/REPORT.md).

## Exact solver

```sh
python algorithm/solve.py algorithm/witness.json
python checks/certificate.py
python checks/verify.py
```

Each JSON row gives two zero-indexed taxa and a nonempty list of all their path lengths. Integers and quoted rational strings such as `"2/3"` are exact. The solver filters labelled split skeletons by path counts, recovers serial diamond counts, enumerates route assignments and solves bounded polyhedra over the rationals. Its output distinguishes infeasibility, an unattained infimum, a unique minimizer, finitely many minimizers and infinitely many minimizers. Its exponential search is intended for small inputs. The [standalone Lean project](lean/palomar/WeightedPaths/formalization.yaml) has ten draft targets and ten unfinished library proofs.
