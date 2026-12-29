# When are maximum-likelihood tree regions connected?

For continuous pattern frequencies, including all tied winners gives a connected region for each connected model family scored by the likelihood supremum. Fixed-priority and strict regions are path-connected for the stationary clock models in the manuscript. In a positive discrete-time Markov tree family, the strict region for one topology has exactly two path components. Giving it last priority yields a disconnected cell of the maximum-likelihood partition. For a symmetric tree family on sign-paired frequencies every deterministic choice of maximizing topology gives disconnected cells.

## A test case

Use binary states with a uniform root. An edge of fidelity `x` flips with probability `(1-x)/2`. Give every edge fidelity `1/2` except the pendant edge of leaf B, whose fidelity ranges over `[-1/2, 1/2]`. Fit each rooted topology on A, B and C. Record the products of signs AB and BC in order `(++,+-,-+,--)`.

For cherry AB the count vectors `(3,3,4,6)` and `(6,4,3,3)` are strict winners. Every continuous path between them in frequency space meets the plane

```text
7(p0 - p3) + 3(p1 - p2) = 0.
```

On that plane, the common AB and BC law at zero fidelity matches or beats every AB fit. The disconnected strict cell becomes a partition cell when AB has last priority. The clock theorem uses stationary continuous-time evolution and has different transition constraints.

For the symmetric model of Theorem 6.2 each topology wins strictly at opposite ends of a segment of sign-paired frequencies. Any connected cell for that label must include the uniform law, which a tie rule can assign to only one label.

## Proofs and reproduction

See the [paper](docs/paper.pdf), [theorem map](THEOREM_MAP.md) and [mathematical sources](PRIOR_WORK.md). The Python source audit uses PyYAML and jsonschema. From the package root run the following commands.

```sh
python3 lean/scripts/sync_palomar.py --check
python3 checks/verify.py
python3 checks/source_audit.py
python3 checks/package.py --check
cd lean
lake build
lake env lean scripts/Audit.lean
lake comparator --config=palomar/MLRegions/comparator.json
```
