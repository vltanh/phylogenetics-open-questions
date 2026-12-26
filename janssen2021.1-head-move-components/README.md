# Components of the first-tier local head-move space

This directory advances [`janssen2021.1`](https://doi.org/10.7155/jgaa.00559): which
phylogenetic networks can be connected by distance-1 head moves?

## Result

For **every number of taxa and exactly one reticulation**, the proposed complete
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

## Paper and exact proof scope

- [Draft manuscript](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Lean definitions](lean/HeadComponents/Defs.lean), [connectivity proof](lean/HeadComponents/Connectivity.lean),
  [non-plane exterior/signature theorem](lean/HeadComponents/Exterior.lean), and
  [literal finite-graph operations](lean/HeadComponents/Literal.lean).
- [Graph correspondence and precise boundary](docs/GraphBridge.md).
- [Verification record](VERIFICATION.md) and [selection/literature notes](RESEARCH.md).

**Lean is source-reviewed and uncompiled.** The first six numbered paper results
prove the explicit cycle-coordinate classification. Three additional results use
literal graph edges: exact local-radius exhaustion, fresh-vertex subdivision and
suppression, and legal contextual split/swap realizations. Actual neighbor
conditions imply the patch representation; no certificate field assumes a desired
move correspondence. The finite rooted-graph model proves root reachability and
excludes directed cycles. Splits preserve all degrees and acyclicity; swaps retain
an explicit pendant-frontier ranking hypothesis.

Global extraction of the cycle decomposition, its full graph-isomorphism
correspondence, and the swap ranking derived from that decomposition remain
hand proofs, independently reviewed and checked through five taxa. The package
is therefore **not a complete raw-graph Lean classification**. No kernel
verification, runtime axiom audit, Comparator, NanoDa, independent human review,
or Palomar acceptance is claimed.

Exterior trees are quotiented by actual rooted-tree isomorphism. Their topology is
retained; equal leaf sets alone do not make two exterior trees equivalent. The
core theorem assumes only the local transition rules and the nonempty-side guard,
not an assumed connectivity or a pre-certified path.

## Exact checks

The checker constructs all first-tier networks through five taxa from literal
graphs, checks every literal distance-1 head neighborhood against the coordinate
rules, computes all connected components, compares the production classifier, and
replays every normalization trace.

| Taxa | Networks | Directed nontrivial adjacencies | Components |
| ---: | ---: | ---: | ---: |
| 2 | 2 | 2 | 1 |
| 3 | 21 | 48 | 4 |
| 4 | 228 | 666 | 23 |
| 5 | 2,805 | 9,300 | 186 |

```sh
python3 checks/verify.py 2 3 4 5
python3 checks/literal.py
python3 lean/scripts/sync_sources.py --check
```

The separate literal-surgery checker also passed 8,192 split contexts, 8,192
swap contexts, all 144 acyclic six-vertex split backgrounds, 9,216 raw-radius
checks, and 6,400 fresh-vertex surgery identities. It includes a valid first-tier
counterexample showing why the unguarded swap statement would be false.

These finite checks support the literal graph bridge. The induction in the proof
draft is unrestricted in the number of leaves.

## Using the classifier

`checks/classify.py` reads JSON with two network objects, `N` and `M`. Each has
`edges` (integer vertex pairs) and `labels` (leaf vertex to taxon string); the
root is vertex `0`. It validates the full input and reports `same_component`.

```sh
python3 checks/classify.py < checks/example.json
```

The prototype uses iterative traversals and a canonical preorder code for the
exterior, with a distinct hole. `checks/normalize.py` separately constructs a
local-move trace in the two-side coordinates. These are tested Python programs,
not code extracted from Lean.

## Palomar handoff

The [submission instructions](SUBMISSION.md) name the project, independent Challenge,
matching Solution, comparator, metadata, and pending commands. The [standalone
archive](submission.zip) has the complete project, manuscript, code, and license.

The package has 23 selected targets and 82 source theorem headers. All source theorem headers and all definitions
match between the standalone Challenge and Solution. Intentional proof holes occur
only in the Challenge. Lean/Mathlib are pinned to `v4.37.0-rc1`; the manifest pins
Mathlib to an exact commit. The package follows the reference
`fischer2025-perfect.3-fixing-taxon-extremum` layout.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex developed the arguments and artifacts;
a separate agent reviewed the mathematics, literal move correspondence, and Lean
source. Original authors have not been contacted. Novelty remains provisional
pending specialist review. Apache-2.0; see [LICENSE](LICENSE).
