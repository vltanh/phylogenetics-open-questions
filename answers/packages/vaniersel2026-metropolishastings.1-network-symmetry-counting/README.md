# Faster symmetry correction for binary phylogenetic networks

The [draft paper](paper.pdf) answers catalogue question vaniersel2026-metropolishastings.1, the source's question about computing the leaf-fixing automorphism order used in Metropolis–Hastings sampling. Its input is a simple rooted binary DAG with a planted root and distinct taxon labels. [Paper source](paper.tex) · [Original question in §4.2 of van Iersel et al.](https://arxiv.org/abs/2608.12430)

| Input structure | Exact result |
| --- | --- |
| Each blob contains at most $k$ reticulations | The count takes $O(2^k n)$ time and $O(n)$ working space on $n$ vertices. The algorithm computes each blob's group order separately. |
| Invariant colors are available | A blob with $a$ reticulations whose two internal parents have equal colors needs $2^a$ ordered comparisons. Optional μ-vectors can reduce $a$. Their preprocessing cost is additional. |
| A tree-based network has $s$ embedded support trees | The group order divides $s$. Odd $s$ certifies rigidity in linear time at unrestricted level. For $s>0$, enumerating support trees gives the exact group order in $O((s+1)n)$ time. |

On a chain of 16 symmetric level-two blobs the answer is 65,536. A run of our Python implementations on 98 vertices took median 4.24 ms for the blob algorithm and 138.22 ms for a whole-network VF2 implementation of the source's Algorithm 3. The work counts are 64 five-vertex comparisons and 16 whole-network extension tests, respectively. The paper also constructs single blobs of arbitrarily high level for which the parity test suffices. The general worst-case question of linear or quadratic time remains open.

## Run the algorithms

The scripts use Python 3.11 and NetworkX 3.6.1. The input file has an `arcs` array of ordered vertex pairs and a `leaves` array of vertex–taxon pairs. Vertex names and labels can be integers or strings. For example, `{"arcs":[[0,1],[1,2],[1,3]],"leaves":[[2,"A"],[3,"B"]]}` has order one.

```sh
python -m pip install networkx==3.6.1
python automorphisms.py network.json
python automorphisms.py network.json --mu
python automorphisms.py network.json --support
python verify.py
PYTHONHASHSEED=0 python benchmark.py
```

The default computes counts on the bridge components. The μ option adds global path-count vectors to the type and port colors. The support option tests parity first, compares embedded support trees when the support count is even and positive, and uses blobs when the input has no support tree. The Python implementation uses NetworkX and dictionaries. The paper gives a deterministic indexed-array realization for the time bound.

[The checker](verify.py) enumerates all 167 topologically numbered networks through eight vertices and compares their orders to exhaustive VF2. It separately tests 160 seeded random networks, six symmetric chains, nine single-blob incidence paths and Batle's dihedral order-eight network. The checker also compares the support-tree factors with brute-force reticulation switching. Path-count colors reduced the number of assignments on 61 of the 160 random inputs. [Benchmark implementation](benchmark.py) · [Support-tree implementation](support.py)

## Lean verification

The Lake project pins Lean and Mathlib to v4.37.0-rc1. With the matching Mathlib cache installed, run `lake build`. From a fresh checkout, `lake update` and `lake exe cache get` fetch the dependencies and their compiled library files.

| Checked statement | Declaration |
| --- | --- |
| Simple parent lists give the ordinary directed graph automorphisms | `SymmetryCounting.graphAutEquiv` |
| All ancestors of fixed vertices in the rooted bridge tree are fixed, including unary chains | `SymmetryCounting.fixed_on_tree` |
| A unique crossing arc between fixed components has fixed endpoints; adding fixed ports preserves automorphisms | `SymmetryCounting.Pieces.unique_crossing_fixed`, `addPins` |
| A partition with fixed pieces and pinned crossing arcs gives a restriction/gluing bijection and a product of group orders | `SymmetryCounting.Pieces.productEquiv`, `count_product` |
| The full adjacency-preserving group order equals the product of the ordered-assignment orbit sizes for the induced pieces | `SymmetryCounting.count_by_piece_orders` |
| Reference assignments have trivial stabilizer and an exact matching orbit | `SymmetryCounting.ordered_free`, `count_matching` |
| The candidate image of a vertex is forced by a walk from a pin; consistency of these images characterizes an isomorphism | `SymmetryCounting.exists_address`, `matches_iff_forced` |
| Binary simple lists admit exactly $2^a$ orders and the group order divides $2^a$ | `SymmetryCounting.number_orders`, `order_dvd_assignments` |
| With constant colors, first-parent choices identify orders with embedded support selections. The group acts freely on support orders, and an odd support count forces rigidity | `SymmetryCounting.supports_equiv_selection`, `order_dvd_supports`, `odd_selections_rigid` |

[SymmetryCounting.lean](SymmetryCounting.lean) contains the parent-order and support proofs. [Decomposition.lean](Decomposition.lean) contains the product theorem. The formal decomposition takes a fixed partition and its pinned crossings as hypotheses. The paper derives them from the undirected bridges of the network. The bridge-finding procedure, incidence-path enumeration, queue implementation and complexity analysis have paper proofs. The Python checker exercises those steps independently of Lean.
