# Draft Lean statements

| Paper | Lean declaration in SparseMasn | Proof work |
| --- | --- | --- |
| Section 2 | grammar_exists | Derive the gall decomposition and construct the full and trimmed states |
| Lemma 1 | recurrence_exact | Show that all topological embeddings are represented, and compute the maximum by induction |
| Theorem 1, sparse evaluation | sparse_evaluation | Build the reverse-search evaluation schedule and prove the uniform charge and storage bounds |
| Theorem 1, height bound | height_bound | Cover all ancestors of a leaf with at most two root-to-leaf paths per network |

Lean uses finite zero-based types for the vertices and leaf labels. Missing trims are inert empty states. The level-one condition is represented by forbidding an undirected simple cycle containing two reticulations. On the stated network class this is the cycle characterization of nontrivial biconnected blocks. Any reticulation's incoming arc is on a cycle, so a bridge has at most one hybrid endpoint.

The sparse transcript counts charged descriptors, sparse row entries, child-entry loads, and reversed-arc scans. It does not formalize wall-clock costs, the array implementation, or execution in a word-RAM semantics. The manuscript provides that complexity argument, and the Python script implements the schedule. The sparse transcript uses a total function for the mathematical scores, with missing rows' entries interpreted as zero. Its storage bound counts the rows that are materialized.

All four proof bodies are unfinished. The Challenge copies the definitions and theorem declarations, and the Solution forwards those declarations to the library. Lean, Lake, and Comparator have yet to run.
