# Components of the first-tier local head-move space

This directory advances [`janssen2021.1`](https://doi.org/10.7155/jgaa.00559): which
phylogenetic networks can be connected by distance-1 head moves?

## Result

For **every number of taxa and exactly one reticulation**, the complete
invariant is the rooted exterior above the unique cycle, with the whole descendant
subnetwork replaced by a marked leaf carrying its taxon set. Two networks are in
the same component exactly when these signatures agree.

The proof represents the unique cycle by two ordered lists of pendant rooted trees
and the focus tree below the reticulation. Head moves split a focus tree, merge it
with a side tree, or swap it with a side tree. Two-move transfers and seven-move
swaps simulate arbitrary forest permutations; splitting decreases the total number
of internal pendant-tree nodes. This connects every core with the same leaf labels.

The draft includes a direct signature-comparison algorithm and a normalizer that
produces explicit local-move traces. It does not require searching network space.
The general question with two or more reticulations remains open.

## Paper and Lean

[Manuscript](docs/paper.pdf) · [LaTeX source](docs/paper.tex)

Lean verifies 23 targets, including the unrestricted classification in cycle coordinates. The rules preserve the core leaf multiset and yield all forest permutations. The exterior retains its rooted tree topology up to leaf-preserving isomorphism. The literal edge-relation proofs cover local-radius exhaustion, fresh-vertex surgery, root reachability, and legal split and swap moves under their stated neighborhood and ranking hypotheses.

The manuscript gives the graph-to-coordinate decomposition, its correspondence up to graph isomorphism, and the swap ranking from the pendant subtree condition. The formal classification applies to cycle coordinates.

[Coordinate connectivity](lean/HeadComponents/Connectivity.lean) · [Signature theorem](lean/HeadComponents/Exterior.lean) · [Literal graph proofs](lean/HeadComponents/Literal.lean)

## Using the classifier

`checks/classify.py` reads JSON with two network objects, `N` and `M`. Each has
`edges` (integer vertex pairs) and `labels` (leaf vertex to taxon string); the
root is vertex `0`. It validates the full input and reports `same_component`.

```sh
python3 checks/classify.py < checks/example.json
```

The prototype uses iterative traversals and a canonical preorder code for the
exterior, with a distinct hole. `checks/normalize.py` separately constructs a
local-move trace in the two-side coordinates. The Python programs implement the classifier and normalizer independently of Lean.

## Build and archive

```sh
cd lean
lake build
```

[Challenge](lean/palomar/HeadComponents/Challenge.lean) · [Solution](lean/palomar/HeadComponents/Solution.lean) · [Comparator](lean/palomar/HeadComponents/comparator.json) · [Palomar metadata](lean/palomar/HeadComponents/formalization.yaml) · [Standalone archive](submission.zip)

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex developed the arguments and artifacts. [Apache-2.0](LICENSE)
