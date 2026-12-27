# Block factorization of parametric multiple alignment polytopes

This draft makes progress on **dewey2006.3** for sparse scored-pair graphs.
The alignment polytope is a Minkowski sum of the biconnected block hulls,
including bridges. The factorization preserves each block's ordered
projection and all optimal ties. Splitting any simple cycle can make the
independent sum too large, even under common affine scores for strings
of length at most two.

The same ordered-projection construction supports larger separators by
conditioning on their traces. The fixed-score implementation uses local
grids. It scores each pair's gaps after deleting double-gap columns.

Run from this package with Python 3.10 or later.

    python checks/demo.py checks/example.json
    python checks/verify.py

The demo computes an exact planar projection and emits a full alignment for
each hull vertex. The JSON specifies labeled ungapped input strings, scored
pairs with rational weights, and two four-coordinate projection axes. The four
coordinates are matches, mismatches, gap spaces and gap runs. Optional
substitution feature vectors can override individual letter pairs. The
Python API also exposes exact scalar and lexicographic support queries, and
a tree-of-bags oracle for small ordered separators.

The graph of scored pairs is part of the input. A dense complete-graph
objective still needs a full-grid solver. The draft leaves practical
whole-genome scaling for that objective open.

- [Draft paper](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md)
- [Block and hull solver](checks/polytope.py), [separator solver](checks/separators.py), and [independent checks](checks/verify.py)
- [Lean model](lean/BlockFactors/Defs.lean) and [draft statements](lean/BlockFactors/Main.lean)
- [Standalone Palomar archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

The Lean toolchain is pinned to leanprover/lean4:v4.37.0-rc1 and Mathlib to
31ce06eaadf4a200c0e1407c5f10953cf606b8f8. Seven theorem proofs remain explicit
placeholders. Lean and Comparator were left uncompiled.

Colin N. Dewey, Peter M. Huggins, Kevin Woods, Bernd Sturmfels and Lior Pachter
posed the question. The-Anh Vu-Le directed the research. OpenAI Codex developed
the factorization, obstruction, algorithms, checks, paper and Lean statements.
