# Maximum-weight disjoint tree paths from endpoint pairs

For weighted endpoint requests on a tree, the manuscript derives a vertex-disjoint packing and a price certificate of equal weight. The sparse-input algorithm uses disjoint sets with additive potentials. For binary leaf paths, vertex disjointness coincides with the edge disjointness in Arnold and Stadler’s published pairing problem.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact rational solver](checks/weighted_paths.py) and [independent subset checks](checks/check.py)
- [Lean certificates](lean/WeightedPaths/Main.lean) and [verification scope](docs/verification.md)
- [Palomar metadata](lean/palomar/WeightedPaths/formalization.yaml) and [standalone source](submission/palomar-submission.tar.gz)

Run the exact checks and Lean build from the package root.

    python3 checks/check.py
    (cd lean && lake build)
    (cd submission && sha256sum -c SHA256SUMS)

The solver reads a JSON object with an integer `vertices`, an undirected edge list `edges`, and a list `requests` of triples `[endpoint, endpoint, weight]`. Vertices are numbered from zero. A weight can be an exact rational string such as `"3/7"`. An optional `root` field supplies the tree root. The output contains the optimal weight, an attaining list of requests and the vertex prices.

    python3 checks/weighted_paths.py input.json

Peter J. Waddell, Rissa Ota, and David Penny posed the question. Christian Arnold and Peter F. Stadler solved the published pairing problem. Robert E. Tarjan supplied the disjoint-set background. The-Anh Vu-Le directed the refinement, with help from OpenAI Codex.
