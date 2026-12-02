# Enumerating parametric near-optimal multiple alignments

Research draft for [`shibuya1997.2`](../../../questions/shibuya1997.2.json).
Shibuya and Imai's Section 5, p. 412 asks for a joint method using
their fixed-score suboptimal enumeration and parametric optimization.
This package lists every alignment that lies within a specified
score tolerance somewhere in a compact polytope of affine scoring
parameters. It attaches the exact parameter region to each path.
It also gives exact possible and forced columns without listing
all qualifying paths.

The method certifies an optimality diagram with shortest-path
queries and uses its cell vertices as the finite set of witnesses
for every prefix. It supports the original `D_i` departure class
relative to a supplied reference. The example includes a three-row
alignment that is never optimal. It comes within tolerance only in
an interior polygon, so checking domain corners or even its entire
boundary would miss it.

- [Draft paper in TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Exact solver](checks/solver.py), [independent checker](checks/verify.py),
  [three-row example](checks/example.json), and [recorded replay](checks/results.json).
- [Draft Lean statements](lean/ParametricAlignments/Main.lean) with nine
  explicit unfinished proofs and no added axioms. The draft targets
  corner certification, path and prefix witnesses, exact thresholds,
  label support, and departure counting. Lean and Comparator
  compilation were deferred.
- [Standalone Palomar source archive](palomar-source.zip), pinned to Lean
  `v4.37.0-rc1` and Mathlib
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

Run from this package directory using Python 3.10 or later.

```sh
python3 -B checks/solver.py checks/example.json
python3 -B checks/solver.py checks/example.json --columns
python3 -B checks/verify.py
```

Each cost or slack form is a JSON list consisting of a constant
and one coefficient per parameter. Give rational coefficients as
strings where needed. Supply a closed interval for each parameter
in `bounds`. Optional `inequalities` are forms that must be at
most zero. Optional `reference` is a list of nonzero row-move bit
masks and `departures` requests exactly that many departures.
All unconstrained paths define the baseline optimum. The library
also accepts generic acyclic graphs with affine costs.

The delay bound applies after constructing the optimality diagram
and suffix tables. The explicit alignment graph and the geometry
preprocessing can grow rapidly. The reference implementation uses
linear gaps in its alignment CLI. The same witness algorithm can
be applied to a state-expanded affine-gap graph. Exact
whole-genome performance was outside the scope of this draft.

Shibuya and Imai proposed the question and the two separate
analyses. The-Anh Vu-Le directed the work. OpenAI Codex derived
the joint witness method, wrote and checked its implementation,
and prepared the manuscript and Lean draft.
