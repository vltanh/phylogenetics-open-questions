# Literal graph bridge and formal boundary

The graph convention is Janssen (2021), Definitions 1 and 7:
<https://doi.org/10.7155/jgaa.00559>, author PDF
<https://www.maths.tcd.ie/EMIS/journals/JGAA/accepted/2021/559.pdf>.

## Hand-proved coordinate bijection

Let `v` be the only reticulation. Its two parent paths are ordinary tree paths
until they meet at their unique lowest common ancestor `s`. They then share the
path to the root. Between `s` and `v` the two paths are internally disjoint.
Every internal path vertex has exactly one child outside the cycle. That child
roots an ordinary binary tree, as does the unique child of `v`. The other
subtrees are exactly the siblings along the `s`-to-root path.

At least one side contains an internal vertex: otherwise there would be two
parallel `s`-to-`v` arcs. This is precisely `Core.Valid`. Conversely, realizing
these pieces constructs a binary rooted one-reticulation network. Removing and
rebuilding the unique cycle are inverse operations up to labelled graph
isomorphism, side reflection, and rooted-tree isomorphism of the pendant pieces.

The exterior is a *spine of actual non-plane binary trees*, not an unordered
collection of clusters. Lean's `Tree.Iso` and `UnorderedTree` retain those shapes.

## Exhaustive local argument

Delete the moving arc `(u,v)`. The old reticulation now has neighbors `p` (the
other parent) and `h` (its child). For a target subdividing vertex `v'` to be at
undirected distance at most two, its arc must be incident with `v`, `p`, or `h`.

| Target | Result |
| --- | --- |
| Arc at `v` | Isomorphic/no-op network; irrelevant to nontrivial adjacency. |
| One child arc of `h` | Split the focus; either child may remain the focus. |
| Side-child arc of `p` | Swap the focus with the adjacent side tree. |
| Parent arc of `p` | Merge adjacent side tree and focus, unless both sides become empty. |
| Parent arc above `p=s` | Directed cycle; invalid. |
| Other outgoing arc of `p=s` | Directed cycle or parallel arc; invalid. |

No other target is within the specified local radius. This proves exterior
invariance and completeness of the coordinate rule list. The two `split*Rev`
constructors in Lean retain both child choices even though the formal tree
syntax is initially plane. Reflection exchanges coordinate sides at zero graph
cost. Every actual use of a local generator or its inverse corresponds to a
legal literal head move.

## What Lean proves

The guarded local rewrite system, binary pendant trees, forest permutation
simulation, flattening termination, full core-fibre connectivity, and equality
of signatures as the complete component invariant. The exterior uses a quotient
by recursively defined rooted-tree isomorphism, with preservation of its actual
taxon multiset proved.

## What is not yet a Lean theorem

The arbitrary-DAG decomposition, its inverse up to graph isomorphism, and the
raw local-target exhaustion above. They are hand proofs, independently reviewed
and tested on all networks through five taxa. The source theorem named
`Network.connected_iff` has the explicit cycle-normal-form type; it does not
silently quantify over an undefined raw graph type. A full raw-graph Lean claim
requires formalizing this bridge. The Python classifier and its runtime also
remain outside Lean. No path-length theorem is claimed merely from `Reach`.

## Independent finite validation

`checks/verify.py` generates networks as literal edge sets by inserting a
reticulation into every pair of valid arcs of every rooted binary tree. This is
exhaustive in tier one: deleting either incoming reticulation arc and suppressing
the resulting degree-two vertices produces an ordinary rooted tree. All graphs
are checked for acyclicity, degrees, leaf labelling, and uniqueness of the root.

It implements Definition 7 literally, checking the distance after deletion and
subdivision before suppression. It then compares every nontrivial raw adjacency
with the full coordinate neighbor set, in both directions, and computes exact
components. No-op edges are removed on both sides. The Python raw encoding lists
side trees top-to-reticulation; the normalizer and Lean use reticulation-to-top.
The conversion explicitly reverses each list.
