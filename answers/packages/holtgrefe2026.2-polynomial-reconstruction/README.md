# Reconstructing level-two and level-three semi-directed networks

The reconstruction algorithm answers the polynomial-time parts of catalogue question
`holtgrefe2026.2`. A binary level-two network can be reconstructed from
$O(n^3)$ adaptive quarnet queries. The same upper bound holds for level-three
networks from quinnets, and simple level-two networks need only $O(n^2)$
queries. The information-theoretic lower bound is $\Omega(n\log n)$ at
both levels. The sharp worst-case query counts remain open.

[Manuscript PDF](docs/paper.pdf) and [TeX source](docs/paper.tex).
The proof uses the encoding theorems of Huber et al. and Holtgrefe et al.,
and the tree-of-blobs reconstruction algorithm of Frohn et al. Deuten's
2025 thesis constructs contracted canonical forms and identifies the
remaining refinement step. The manuscript gives the exact attributions.

## Reference implementation

Run the bundled example and deterministic checks.

```sh
python3 reconstruct.py examples/two-blobs.json
python3 checks/verify.py
```

The executable implements maximum-reticulation seed search, insertion,
local all-pairs restriction, and gluing. For a general network, provide its
tree of blobs as `blob_tree`, supplied by Algorithm 1 of Frohn et al. The
`source` field in the bundled fixture is a synthetic graph used as an
oracle. For explicit oracle answers, provide `taxa`, `oracle_records`,
`level`, and the same tree of blobs. Each network record has a leaf
dictionary and edges stored as `[endpoint, endpoint, directed]`, with
the tail first for directed edges. The output counts distinct actual
oracle queries and the simulated restrictions separately.

## Lean and Palomar

The [pinned Lean project](lean/) proves the finite seed criterion,
oriented insertion identity, distinguishing query property, filter
invariant and query budgets. Given a finite, nonempty candidate set whose
observations identify candidates up to equivalence, an adaptive query
tree of depth at most the size of the set minus one suffices. The graph
restriction operation, encoding theorems and tree-of-blobs construction
enter at the manuscript level.

The [standalone source archive](submission/palomar-submission.tar.gz)
contains the Lean project, Challenge, Solution, Comparator configuration,
Palomar metadata, manuscript, executable, and checks.
[SHA-256 checksum](submission/SHA256SUMS).

The-Anh Vu-Le directed the project.
