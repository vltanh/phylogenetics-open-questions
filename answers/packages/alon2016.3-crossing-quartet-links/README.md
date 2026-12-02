# Links and small obstructions for crossing-quartet hypergraphs

This draft advances **alon2016.3**. The link at a pair of leaves is a
permutation graph, and all permutation graphs occur as such links. If
every disagreement contains a fixed leaf, the link at that leaf is exactly
a complete multipartite three-graph. Exhaustive enumeration gives two,
seven and seventeen isomorphism classes of minimal induced obstructions
on five, six and seven vertices. Finiteness of the full obstruction family
remains open.

- [Manuscript](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Exhaustive check](checks/verify.py) and [recorded masks](checks/results.json)
- [Lean draft](lean/QuartetLinks/Draft.lean) and [Palomar files](lean/palomar/QuartetLinks/)
- [Standalone Palomar source archive](palomar-source.tar.gz)

## Source and scope

The original paper defines a tree pair using two unrooted trivalent
trees on the same leaf set. Section 6, p. 734 asks about induced forbidden
four-graphs in the disagreement hypergraph. Since the class is hereditary,
the paper’s finiteness question concerns inclusion-minimal induced
obstructions. Its reference for the complete six-vertex obstruction is
Alon, Snir and Yuster, §5, Lemma 5.2. Pachter’s later preprint addresses
asymptotic quartet distance, a question about the number of edges rather
than their full pattern. [Original paper](https://doi.org/10.1137/15M1041754) · [Alon–Snir–Yuster, Lemma 5.2](https://math.haifa.ac.il/raphy/papers/sub-compat.pdf) · [Pachter, arXiv:2608.03542](https://arxiv.org/abs/2608.03542)

The source comparison covered the repository, open and closed pull
requests, and the primary literature. The pair-link proof uses the
comparison of attachment points on an oriented path. For all edges
through one anchor, the two remaining trees are identical and relocating
the anchor detects exactly the triples whose medians lie on the
attachment-to-attachment path. These results concern compatible sets of
crossing edges in the full hypergraph. The manuscript records why the
obvious odd-cycle lift from pair links already has a smaller obstruction.

## Reproduction and Lean

Run the following from this directory.

    python checks/verify.py

The check generates every labelled trivalent tree through seven leaves.
It computes each quartet by paths and by separating edges and verifies
agreement of the two encodings. The output lists canonical masks of all
minimal obstructions in that range and independently checks both link
characterizations on all generated tree pairs.

The source project pins Lean v4.37.0-rc1 and Mathlib revision
31ce06eaadf4a200c0e1407c5f10953cf606b8f8. The two directions of
Theorem 1, Theorem 2 and the exhaustive Proposition 3 are drafted with
unfinished proofs. Lean elaboration and Comparator were deferred. The
enumeration has an executable check apart from the Lean draft.

The-Anh Vu-Le directed the research. OpenAI Codex developed the argument
and drafted the manuscript, executable checks and Lean code. The
original problem and earlier forbidden complete four-graph are credited
to the cited authors.
