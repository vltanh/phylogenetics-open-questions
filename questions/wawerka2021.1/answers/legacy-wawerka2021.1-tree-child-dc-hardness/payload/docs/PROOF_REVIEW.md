# Exact reduction for independent review

Source semantics: Wawerka et al. (2021), p. 17:3 explicitly permits repeated
species labels in a gene tree. The 2022 article says the same in “Trees and
networks.” Their equation (1) is `sum_gene_edges(distance(Mu,Mv)-1)`.

Input is an unweighted three-terminal-cut graph with n nonterminal vertices,
m edges and three distinct terminals A,B,C. A coloring fixes the terminals and
assigns each nonterminal one of A,B,C. Its cut size is the number of differently
colored edge endpoints. This is equivalent to the usual deletion formulation.

Set H=n+6, D=2m+4n, L=mH+D+3. All are integers.

## Literal network

Root R has children outgroup o and H1. H1 has children arm A and H2; H2 has
children arms B,C. Every arm consists of L binary stem vertices, each with a
private leaf and a continuing edge, followed by a binary spine of n port
positions. At spine position j the children are port P_aj and the next spine
vertex. The final spine vertex has fixed leaves anchor a and tail a.

Each P_aj has a private leaf d_aj. For every nonterminal j create:

* r1_j with parents P_Aj and P_Bj;
* a tree vertex U_j as the child of r1_j;
* U_j's children are private leaf y_j and r2_j;
* r2_j has parents U_j and P_Cj, and child x_j.

These are all arcs. There are 13+6L+14n vertices and 7+3L+5n species.
Every nonleaf has a nonreticulation child, and all degrees are binary.
Each of the two reticulations contributes one choice. Write a_j in {A,B}
for the parent of r1 and c_j in {false,true} for whether r2 selects C.
Then x_j is in arm C when c_j=true and arm a_j otherwise. Every 3-coloring
is realizable; C has two realizations, differing only in y_j's position.

Temporal certificate, with P=L+n+4:

* R,H1,H2 have times 0,1,2;
* stem vertex t has time 3+t; spine vertex j has time 3+L+j;
* A/B ports and r1 have time P;
* C ports, U and r2 have time P+1;
* every leaf has time P+2.

Tree arcs strictly increase time, reticulation arcs preserve time. In
particular, reticulation parents are incomparable, so the tree-child network
is normal. Its leaves are contemporaneous. Reticulations are never adjacent.

Every switching is a rooted tree after unary suppression because all vertices
retain a route to a labeled leaf. Conversely, every full-taxon displayed tree
is a switching tree (the source's published Lemmas 6–7).

## Exact depth accounting

Before each arm's stem the depths are b_A=2 and b_B=b_C=3. In a switching tree
the depth of every taxon is the following baseline plus a nonnegative increment:

| Taxon | Baseline | Increment |
|---|---:|---:|
| o | 1 | 0 |
| anchor/tail of arm a | b_a+L+n+1 | 0 |
| stem leaf t of arm a | b_a+t+1 | 0 |
| port dummy d_aj | b_a+L+j+1 | 1 iff its port keeps its reticulation child |
| y_j | L+j+4 | [a_j=B]+[c_j=false] |
| x_j | L+j+5 | [a_j=B and c_j=false] |

All spine/stem vertices remain binary because of private leaves, so no
unaccounted depth changes occur. In the coverage sum (one of every species),
the total increment per variable j is 2,4,2,3 in states A,B,C-from-A,C-from-B,
respectively. It is at most 4.

For any two graph labels in the same arm their root paths share an arm stem
of length L, so their LCA depth h lies between L and L+H. For labels in
different arms h is 1 or 2. This includes repeated-edge/loop stress tests,
although hardness only needs simple graphs.

## Literal gene tree

For each graph edge uv take the three-leaf gadget `((x_u,x_v),o)`, with
anchors substituted for the terminals. For every non-outgroup species s,
also take the two-leaf coverage gadget `(s,o)`. Join all gadgets by any
rooted binary spine. Thus every species occurs in the gene, even all
auxiliary leaves. There are `3m+12+6L+10n` gene leaves.

Every gadget root and joining-spine vertex maps to R because it contains o
and a non-o taxon. The only internal mapped vertices possibly below R are
the m edge-cherry LCAs. The tree identity

`DC = sum_leaf mapped_depth - sum_all_internal mapped_depth - mapped_root_depth - |E(G)|`

therefore gives, for each individual switching s,

`DC(G,T_s) = B + delta_s - sum_e h_e(s)`.

B is the sum of all baseline leaf occurrences minus |E(G)|; it is computed
directly from the preceding tables. Edge gadgets contribute at most 2m to
delta, and coverage gadgets at most 4n, so `0 <= delta_s <= D`.

If u is the number of uncut graph edges, then

`L*u <= sum_e h_e(s) <= L*u + m*H`.

Set threshold `K=B+D-L*(m-k)` for 0<=k<=m. If the switching coloring has
at most k cut edges, then its cost is at most K. If it has at least k+1 cut
edges, its cost is at least

`B-L*(m-k-1)-mH = K+3`.

Thus **every switching individually** satisfies

`DC(G,T_s) <= K  iff  cut(color(s)) <= k`.

Surjectivity of switchings onto 3-colorings completes the many-one reduction.
The construction has polynomial size because L=O(mn+m+n). K is nonnegative:
every non-o baseline is at least 3, every graph-label baseline is at least
L+3, and `B = sum_edges(Bu+Bv-5)+sum_species(Bs-3)+2 >= m*(2L+1)+2`.
NP membership follows by guessing one incoming arc per reticulation and
computing all gene LCAs and path lengths in polynomial time.

The checker constructs actual adjacency lists, independently suppresses
unary vertices, computes literal binary root paths and the recursive gene
cost, then checks the identity and every threshold. It currently passes
700 switchings of 82 graph instances. It is a check, not the proof.
