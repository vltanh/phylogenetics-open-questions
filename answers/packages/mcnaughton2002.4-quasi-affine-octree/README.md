# Quasi-natural affine A* with octree suffix bounds

The alignment search applies Altschul’s quasi-natural rule to every full column. A gap continues only if the immediately preceding column has the same gap direction for that pair. An intervening double gap has zero pair cost and causes a later single gap to reopen. An octree value is indexed by the projected previous mask, including the empty mask.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Primary sources](docs/sources.md)
- [Exact solver](checks/align.py), [replay](checks/verify.py) and [results](checks/results.json)
- [Lean scope](LEAN.md), [standalone source archive](palomar-source.zip) and [SHA-256](palomar-source.zip.sha256)

The solver and checks use the Python standard library and require Python 3.10 or later.

    python checks/align.py A AB ABA AB --opening 5 --extension 1 --triplet 0,1,2 --leaf-side 2
    python checks/verify.py
    python checks/oracle.py

The CLI accepts ungapped rows. Triplet indices are zero-based. Pick triplets that share no pair of rows. The implementation adds all remaining pairs. The first gap column costs the extension plus the opening surcharge. The library accepts an integer substitution function and nonnegative integer weights for individual pairs.

The octree retains all child shells on one active path and stores at most one full leaf. With fixed leaf size, the auxiliary space for one triplet heuristic is quadratic in the longest axis, including regeneration. Search records consume additional space. Biological reference agreement and runtime on historical benchmark instances remain open for this implementation.
