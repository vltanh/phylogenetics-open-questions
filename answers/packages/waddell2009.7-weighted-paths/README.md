# Maximum-weight disjoint tree paths from endpoint pairs

Draft refinement for waddell2009.7. The published Arnold–Stadler solution gives exact algorithms for edge-disjoint leaf paths. This package gives a nearly linear algorithm for vertex-disjoint paths and an exact vertex-price certificate. On binary trees the two notions coincide for leaf pairs.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact Python solver](checks/weighted_paths.py) and [checks](checks/check.py)
- [Draft Lean definitions](lean/WeightedPaths/Defs.lean) and [targets](lean/WeightedPaths/Main.lean)
- [Palomar metadata](lean/palomar/WeightedPaths/formalization.yaml) and [standalone source](submission/palomar-submission.tar.gz)

From the package root, run:

    python3 checks/check.py
    python3 checks/package_submission.py
    (cd submission && sha256sum -c SHA256SUMS)

The command below takes a JSON object with a vertex count in vertices, an edge list in edges, and triples [endpoint, endpoint, weight] in requests. Vertices are numbered from zero to one less than the vertex count. Weights can be exact rational strings such as "3/7". An optional root field selects the tree root.

    python3 checks/weighted_paths.py input.json

Output includes an optimal weight and attaining pairs, together with the price at each vertex. The catalogue records the published resolution separately from the new refinement. The Lean solution has four unfinished proofs. Lean and Comparator compilation were deferred. The complexity analysis and data structures are described in the paper and implemented in Python.

Peter J. Waddell, Rissa Ota, and David Penny posed the question. Christian Arnold and Peter F. Stadler solved the published pairing problem. Robert E. Tarjan supplied the disjoint-set background. The-Anh Vu-Le directed the refinement, with help from OpenAI Codex.
