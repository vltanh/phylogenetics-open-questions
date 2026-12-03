# Nine facets for affine alignment with one exceptional letter

This draft partially answers **dewey2006.6**. When one sequence is uniform
and the other has one exceptional letter, the full mismatch–space–gap-run
alignment polytope has at most eleven vertices and nine facets. Both bounds
are attained by the infinite family ACA^(m−2) versus A^(m+3) for m at least
four. The construction gives every vertex and relative facet for any
positive lengths and marked position in the class.

Run from this directory with Python 3.10 or later.

    python checks/demo.py ACAA AAAAAAA --witness
    python checks/verify.py

The demo takes the marked sequence first and the uniform sequence second.
The output uses native coordinates (mismatches, spaces, gap runs). Each
facet record [a,b,c,h] means a*x+b*s+c*g <= h in the polytope's affine hull.
Vertices supply that affine hull also in degenerate dimensions. The optional
witnesses give an alignment word at each vertex: D advances both rows, H
advances the first, and V advances the second.

The solver recognizes the class with one scan. After that it constructs the
hull using a constant number of arithmetic operations on lengths and
position. Witnesses can be written in time linear in their length.
Facet statistics for broader sequence classes remain open.

- [Draft paper](docs/paper.pdf), [TeX](docs/paper.tex), and [source audit](SOURCE_AUDIT.md)
- [Facet solver](checks/facets.py), [witness construction](checks/witness.py), and [independent affine-grid checks](checks/verify.py)
- [Lean model](lean/NineFacets/Defs.lean) and [draft statements](lean/NineFacets/Main.lean)
- [Standalone Palomar source](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Lean is pinned to leanprover/lean4:v4.37.0-rc1 and Mathlib to
31ce06eaadf4a200c0e1407c5f10953cf606b8f8. Seven proofs are unfinished.
Lean and Comparator were left uncompiled.

Colin N. Dewey, Peter M. Huggins, Kevin Woods, Bernd Sturmfels and Lior Pachter
posed the question. The-Anh Vu-Le directed the project. OpenAI Codex developed
the formulas, proofs, solver, checks, paper and draft Lean statements.
