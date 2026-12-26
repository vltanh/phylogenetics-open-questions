# Exact score barriers for block-local edits in sequence annealing

This partial answer to `pachter2007.5` examines the score landscape in Schwartz's thesis. If the scored sequence pairs decompose into blocks attached at single rows, a weighted Cartesian product represents the score and a specified block-local edit neighborhood. The algorithm computes the greatest score floor that permits a path between two alignments. It can also test, at a prescribed floor, whether any better solution or any global optimum is reachable. It searches the separate block graphs and returns a witness.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and prior-work audit](SOURCE_AUDIT.md)
- [Exact product reachability and barriers](checks/barriers.py), [alignment model and lift](checks/alignments.py), and [independent checks](checks/verify.py)
- [Draft Lean](lean/BlockBarriers/Main.lean), [pinned dependencies](lean/lake-manifest.json), and [Palomar metadata](lean/palomar/BlockBarriers/formalization.yaml)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [SHA-256](submission/SHA256SUMS)

Run `python checks/verify.py` with Python 3.10 or later and no third-party dependencies. The check compares 1,280 threshold and best-floor queries with direct product-graph traversal, checks all 3,969 alignment tuples in a coherent three-row example, and tests two triangular blocks against exhaustive full-display enumeration. An example requiring interleaving raises the attainable floor from 7 to 9.

Use `make_block_problem` with sequence lengths, row blocks in an order where each intersects its predecessors in at most one row, and signed posterior gains indexed by residue pair. The code enumerates block displays, including their column order, and builds the graphs that permit merge, split and zero-score swap moves. The graph algorithm can also use other explicit finite undirected factor graphs. `floor_path` tests reachability at a given floor and `highest_floor` returns the best rational floor and a path. `lift` reconstructs a full display from a tuple. The target of the result is the specified projected move graph. Full-display moves can affect several block projections simultaneously. The method costs polynomial time in the explicit factor graphs, which can be exponential in a block's number of residues.

Ariel Shaul Schwartz posed the landscape question. The-Anh Vu-Le directed the draft. OpenAI Codex contributed the product-graph argument in this setting, alignment construction, code, checks, manuscript and draft Lean. Six Lean theorem proofs have explicit placeholders. Lean and Comparator compilation were deferred.
