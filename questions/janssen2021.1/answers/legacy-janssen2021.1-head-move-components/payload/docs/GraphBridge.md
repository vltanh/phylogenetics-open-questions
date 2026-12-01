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

The original coordinate library proves the guarded local rewrite system, binary
pendant trees, forest permutations, flattening termination, full core-fibre
connectivity, and equality of signatures as the complete component invariant.
Exterior trees are quotiented by actual rooted-tree isomorphism.

`Literal.lean` additionally defines actual edge relations, a fresh subdivision
vertex, deletion of the old head, and a bijection reusing its name. It proves:

1. The radius condition is equivalent to the target meeting `v`, its other
   parent `p`, or child `h`, from the actual incoming/outgoing neighbor equations.
2. The fresh-vertex procedure equals the stated delete/insert arc formula.
3. Raw local neighbor equations imply the displayed split/swap patch; the patch
   correspondence is derived, not assumed in a certificate field.
4. Both patches preserve every in/out degree by explicit neighbor bijections.
5. Splits preserve an increasing rank by exchanging the ranks at `v,h`. Swaps
   preserve a rank when the explicit frontier inequality `r(v)<r(a)` holds.
6. These operations are legal literal distance-1 head moves on finite rooted
   binary tier-one graphs, with the root and labels unchanged. Edges sourced
   outside the stated patch vertices are unchanged.
7. The intrinsic degree and rank conditions imply root-to-every-vertex
   reachability and exclude directed closed walks. Leaf labels are injective;
   their actual image is the taxon set, with no ambient-label surjectivity claim.

## What is not yet a Lean theorem

The arbitrary-DAG cycle decomposition, its inverse up to full graph isomorphism,
and the swap frontier rank extracted from this decomposition remain hand proofs.
In particular, no Lean theorem yet lifts the whole coordinate reachability proof
to arbitrary raw network graphs. These are independently reviewed and tested on
all networks through five taxa. `Network.connected_iff` still has the explicit
cycle-normal-form type. The additional graph theorems have their own concrete
raw edge types and stated hypotheses; they do not silently enlarge its scope.

The swap rank hypothesis is necessary at this level of generality. When the
other parent `p` is the cycle top, the apparent side target can lie on the other
arm and produce a directed cycle. `checks/literal.py` includes a valid first-tier
counterexample. Deriving the appropriate frontier from the global cycle
structure is part of the remaining bridge.

The Python classifier and its runtime also remain outside Lean. No general
path-length theorem or counting theorem is claimed merely from `Reach`.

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
