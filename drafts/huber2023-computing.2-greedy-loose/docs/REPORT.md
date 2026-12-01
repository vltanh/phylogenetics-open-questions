# Scope and verification

The input is a nonempty profile of compressed rooted 1-nested networks on one nonempty common taxon set, or their equivalent observed set-pair encodings. Every single observed feature brings its empty-second-set companion. This preserves the closure requirements on every partial choice. Infeasibility is then witnessed by a generator pair or triple. The manuscript protects the original default majority thresholds. Tie priority is part of the greedy output convention. The loose output is neutral and independent of the choice of order.

The integer search budget bounds omitted feature support. It can also be used with any positive integer weights in the theorem. A deleted companion can be recovered on output by taking the closure; this only lowers the actual loss. The hardness proof counts informative observed clusters of occurrence one and has three depth-two inputs. Its tree-only hardness threshold was known before this work.

| Draft Lean target | Manuscript |
| --- | --- |
| `obstruction_card`, `obstruction_test` | Theorem 1 on observed feature closures |
| `universal_loose` | Theorem 2, compatibility and common intersection |
| `default_protection` | Source Lemma 20, default thresholds |
| `greedy_optimal` | Theorem 2 for an arbitrary compatible protected seed and supplied order |
| `bounded_loss` | Theorem 3, bounded search soundness and completeness |
| `three_tree_reduction` | Theorem 3, explicit reduction, shift in the threshold and support-one features |

Lean works on finite taxon subsets of the natural numbers. The endpoints of an original graph edge are ordered for a canonical indexing of its subdivision. The algorithmic recursion is represented explicitly. The quantitative operation costs are justified in the paper. The source network decoder and graph-to-feature routines are executable Python. The proof-code statements use their set-pair input representation.

## Executed checks

- Tectonic produced a four-page PDF. PDF metadata and extracted text were checked.
- The oracle produced all 52 compatible three-taxon encodings. One hundred reproducibly sampled profiles from this universe and one four-taxon triple obstruction were tested against the exhaustive closure choices. Among 1,094 closed compatible choices the greedy, loose, and optimal-loss conclusions all agreed. Each of the three returned encodings was reconstructed into a network and independently re-encoded. All 64 simple graphs on four named vertices passed the three-input reduction and optimal threshold checks.
- The command-line example was executed. The graph format accepts a root, edges and one leaf vertex per taxon.
- Static source policy, metadata validation, and exact matching of seven library, Challenge and Solution target signatures passed. Seven substantive library proofs retain explicit holes. Challenge placeholders are separate. Lean compilation, kernel verification and comparator execution were deferred.
