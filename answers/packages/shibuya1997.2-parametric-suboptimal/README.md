# Enumerating parametric near-optimal multiple alignments

The [manuscript](docs/paper.pdf) addresses the joint parametric and
suboptimal analysis proposed by Shibuya and Imai in Section 5, p. 412.
For affine costs over a compact parameter polytope, the method enumerates
paths that satisfy a score tolerance somewhere in the domain and gives the
exact qualifying region for each path. The alignment grid represents each
alignment by its row moves. The graph formulation also supports fixed-reference
departure classes and queries for possible and forced columns.

Shortest-path queries construct and certify the lower-envelope diagram.
Its cell vertices provide a finite search set for prefix witnesses. The
fixture contains a three-row alignment that lies within tolerance only in
an interior polygon. Even searching the entire domain boundary would miss it.
Waterman's pairwise prefix pruning tracks near-optimal score hyperplanes
across a parameter range. The manuscript treats individual paths and a
common witness for all moves in each prefix.

- [Manuscript source](docs/paper.tex) and [PDF](docs/paper.pdf)
- [Exact solver](checks/solver.py), [replay](checks/verify.py),
  [boundary checks](checks/oracle.py), [fixture](checks/example.json),
  and [recorded output](checks/results.json)
- [Lean and Comparator scope](LEAN.md)
- [Standalone archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

Run from this package directory with Python 3.10 or later.

```sh
python3 -B checks/solver.py checks/example.json
python3 -B checks/solver.py checks/example.json --columns
python3 -B checks/verify.py
python3 -B checks/oracle.py
```

Each cost or slack form is a JSON list with a constant followed by one
coefficient per parameter. Write fractional coefficients as strings.
The `bounds` field gives a finite closed interval for each parameter.
Optional `inequalities` are affine forms constrained to be at most zero.
An optional `reference` gives nonzero row-move bit masks, and `departures`
specifies an exact count of departures from that path. The baseline optimum
uses all paths. In the generic graph API, an edge record identifies a transition.
Equal records describe the same transition, and distinct records may give
parallel transitions.

The output-sensitive delay bound applies after constructing the optimum
diagram and suffix tables and excludes attachment of each validity region.
The size of the explicit alignment graph and the cost of geometric preprocessing
can grow rapidly. The CLI uses linear gaps. State-expanded affine-gap models
can be represented using the graph API.
