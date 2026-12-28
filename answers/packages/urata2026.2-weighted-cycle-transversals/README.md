# Duplicate-free cycle-basis orientation with arbitrary indegrees

For any basis of simple cycles in a connected undirected phylogenetic network, the cycles of a rooted orientation admit representative vertices with multiplicities equal to their indegree excesses. An integral flow feasibility test enumerates the admissible histograms of cycle choices with polynomial delay. The orientation routine tries each such histogram once per root edge. On an explicit binary family, this cuts exhaustive running time exponentially relative to materializing and scanning the representative tuples.

[Manuscript](docs/paper.pdf) · [Review and proof scope](docs/REPORT.md)

Run the non-binary example and exact regression checks from the package directory.

```sh
python3 -B weighted_orientation.py examples/nonbinary-theta.json
python3 -B checks/verify.py | diff -u checks/results.json -
(cd submission && sha256sum -c SHA256SUMS)
```

Inputs specify undirected edges between integer vertex labels. The optional `basis` lists the vertices of each simple cycle in cyclic order. The program constructs a fundamental basis when the input omits a basis. The CLI prints the first orientation or null. The Python API exposes enumeration and an orientation search with a user-supplied membership test.

The pinned Lean project verifies the finite rank inequality, weighted matching, prefix assignment equivalence, and profile counts. The manuscript supplies the graph arguments, flow algorithm and running-time analysis. The Lean Challenge, Solution, Comparator configuration and formalization metadata are under [lean/palomar/WeightedCycleOrientation](lean/palomar/WeightedCycleOrientation/).

```sh
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

Run `python3 -B checks/package_submission.py` from the package directory to regenerate the deterministic archive.
