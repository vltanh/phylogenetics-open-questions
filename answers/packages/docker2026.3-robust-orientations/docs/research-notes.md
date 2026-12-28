# Selection and scope notes

## First candidate: binary unit-cost indel parsimony

The initial target was catalogue question `chindelevitch2006.1`. Chindelevitch,
Li, Blais and Blanchette, *On the inference of parsimonious indel evolutionary
scenarios* (2006), prove hardness using a star tree and leave the binary-tree
case open. The later paper by Moutet, Rivals and Pardi, *Algorithms to
reconstruct past indels: The deletion-only parsimony problem* (2025), explicitly
reports that the complexity on binary trees is still unknown.

Sources:

- Original paper: https://doi.org/10.1142/S0219720006002168
- Later primary paper: https://doi.org/10.1371/journal.pcbi.1012585

The obvious replacement of a high-degree star by a binary tree does not give a
valid unit-cost reduction. New internal branches permit changes that affect
several leaves at once. Private optional characters can change on those
branches, and the original star objective no longer decomposes in the required
way. Very large branch-dependent costs can forbid such internal events, but
that changes the unit-cost model in the question. No invariant forcing the
required ancestral states was established. This question remains open; this
directory claims no indel-parsimony result.

A minimal illustration uses one aligned position: two leaves carry a letter
and two have a gap. On the rooted four-leaf star, either ancestral state
requires at least two unit events, and two suffice. On the rooted binary tree
grouping the two letter leaves into one clade, a single insertion on that
clade's incoming edge suffices; alternatively, choose the letter at the root
and delete it on the other clade. Thus an unconstrained binary refinement can
change the optimum from two to one even in a single column. A hardness proof
needs additional structure to prevent this sharing in its encoded instances.

## Pivot: robust st-orientations

Catalogue question `docker2026.3` is Question 3 on page 30 of Döcker and Linz,
*Orientations without transitive arcs for cubic graphs and phylogenetic
networks*, arXiv:2608.28654v1. It asks about arbitrary simple undirected graphs
with designated vertices `s,t`. In particular, it permits degree-two vertices.
The question is distinct from the binary phylogenetic-network problem treated
elsewhere in that paper.

Source: https://arxiv.org/abs/2608.28654

The paper's Theorem 4.6 supplies NP-completeness of non-transitive
st-orientations on cubic graphs, and the statement of Question 3 explicitly
identifies its `q=1` case with that problem. Replacing each edge by a path of
length `q` therefore gives a useful reduction, provided both arbitrary
orientations of the replacement paths and exactly-`q` reversals are treated
correctly. Those are the substantive issues addressed in the accompanying
proof.

The result uses exactly `q` distinct reversed arcs, as in the question. It does
not silently substitute an at-most-`q` condition. The two conditions differ on
general acyclic digraphs: reversing all three arcs of a transitively oriented
triangle leaves an acyclic orientation, whereas reversing its long arc alone
creates a directed cycle. Uniform subdivision provides the exact reduction
despite this distinction.

The strengthened result characterizes every at-most reversal budget after
uniform subdivision. The degree-two incidence lemmas also show that the
hardness instances have maximum degree three. The work does not settle
Question 1 (higher regular degree), Question 2 (cubic graphs without
four-cycles), or Question 4 (network-class gadgets).

## Verification boundaries

The Lean development proves the graph construction, orientation equivalences,
acyclicity semantics, simplicity, and exact vertex and edge counts. Prior
NP-completeness and the identification of its non-transitivity condition with
one-arc safety are cited from Döcker and Linz; they are not introduced as Lean
axioms. The polynomial-time encoding and fixed-parameter certificate
enumeration are standard complexity deductions stated separately in the
paper. The package does not claim a formalized Turing-machine theory of NP.

The independent Python check exhaustively tests small instances, including
all orientations of the subdivided graphs for the path-coherence claim. It is
a supplementary error check and is not used as a premise of a Lean theorem.

Prepared with OpenAI ChatGPT. No author of the cited papers has endorsed this
work, and no human review is recorded.
