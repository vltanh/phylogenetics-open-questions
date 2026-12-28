# Minimum-face COOP networks from unweighted disk fillings

[phipps2012.1](../../../questions/phipps2012.1.json) · [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Proof map](docs/FORMALIZATION.md) · [Source review](SOURCE_AUDIT.md) · [Verification](VERIFICATION.md)

**Partial.** For a fixed taxon order, a minimum-face realization of a circular split metric can be constructed in \(2^{O(r\log(r+2))}\operatorname{poly}(L)\) time, where \(L\) is input bit length. The decision problem with a binary face cap belongs to NP. Unrestricted polynomial-time solvability and NP-hardness remain open.

Draw each positive split as a chord joining gaps between the taxa. For distinct gaps \(i,j\), let \(\delta(i,j)\) be one plus the maximum number of disjoint chords strictly separating them. The parameter \(r\) is the largest such requirement. It can stay at three while the optimum grows arbitrarily.

**The face optimum equals the minimum number of interior vertices in a triangulated disk whose unweighted distances between boundary gaps dominate \(\delta\).** The proof constructs weighted networks by removing triangles and routing demands on the remaining disk. This works with zero distances and with arbitrary positive reweightings of a given support. When every diagonal occurs, the problem is exactly isometric disk filling of a cycle.

The largest optimum on \(n\) taxa is \((1/6+o(1))n^2\). In a disk preserving all distances of its boundary cycle, the number \(f\) of interior vertices satisfies \(6f\ge n^2-(4+n\bmod 2)n+6\). The [area calculation](checks/area.py) gives a lower bound for arbitrary support from the adjacent minors of the requirement table. For disks retaining at least a fixed fraction \(0<\alpha\le1\) of each boundary distance, the sharp leading constant is \(\alpha^2/6\).

## Construct a network

Use Python 3.11 or newer from the package root. The searches use the standard library and are intended for small instances.

~~~sh
python3 -B checks/fillings.py checks/example-metric.json
python3 -B checks/fillings.py --contour checks/example-metric.json
python3 -B checks/boundary_dual.py checks/example.json
~~~

[The matrix](checks/example-metric.json) has unit weight on every diagonal of a hexagon. Its minimum is three bounded faces. [The default search](checks/fillings.py) glues disks along geodesics. [The contour search](checks/contours.py) uses a forest rooted at the gaps and stores the distance constraints of each fragment. Both use triangle peeling to assign rational edge lengths and check the result by exact shortest paths.

The construction input is a square symmetric JSON matrix with zero diagonal and at least three taxa listed in the prescribed order. Use integers or quoted rational numbers. The output records the bounded-face count and an embedding in the format read by [the disk converter](checks/boundary_dual.py).

| Embedding field | Meaning |
| --- | --- |
| `edges` | Triples of vertex identifiers and nonnegative edge length. Identifiers start at zero. |
| `rotations` | One cyclic list of outgoing darts per vertex. Edge \(k\) gives dart \(2k\) at the first endpoint and \(2k+1\) at the second. |
| `terminals` | Distinct leaves in the given cyclic order, allowing reflection. |

The converter returns all distances from interval minimum cuts in the disk dual. [The embedding example](checks/example.json) is a separate input with fractional weights. The scripts use nonnegative lengths. The paper treats strict positivity by removing and restoring singleton weights.

## Formal scope

[Lean](lean/CoopMinimumFaces/Main.lean) proves the size and potential criteria, the equivalence between rank and hidden-vertex bounds on disk maps, and the conversion of a numerical triangle shelling to a normalized COOP network. It includes the packing exchange, coloring, capacity and distance-profile arguments. It proves the area bounds from oriented triangle and geodesic data, the exact cycle sums and the distance comparison for the annulus. The geometric connection to drawings, the existence of the shelling on triangulations and the running-time analysis are explained in the [proof map](docs/FORMALIZATION.md).

[Challenge](lean/palomar/CoopMinimumFaces/Challenge.lean) · [Solution](lean/palomar/CoopMinimumFaces/Solution.lean) · [Comparator](lean/palomar/CoopMinimumFaces/comparator.json) · [Metadata](lean/palomar/CoopMinimumFaces/formalization.yaml) · [Standalone archive](submission/palomar-submission.tar.gz) · [Checksum](submission/SHA256SUMS)

Paul Phipps and Sergey Bereg posed the question. The-Anh Vu-Le directed the work. OpenAI Codex assisted with the mathematics, formal proofs, manuscript and executable checks.

[Apache-2.0](LICENSE) · [Third-party notices](lean/THIRD_PARTY.md)
