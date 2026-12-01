# Two-card reconstruction: mathematical checkpoint

**Superseded exploratory checkpoint. Question-level status: Partial.** The completed finite claims and their exact scope are in `paper.tex`; the candidate asymptotic route and remaining gaps are in `asymptotic-research-note.md`. No almost-all theorem is claimed by this package.

## Candidate statement, not established by this package

Fix a leaf set X with l >= 3. Among the isomorphism classes of binary
phylogenetic networks on X with reticulation number r, choose uniformly.
As r tends to infinity, with probability tending to one every pair of
distinct leaf cards reconstructs the network, and no single card does.
Thus the reconstruction number is exactly two, with probability tending
to one. The comparison class includes nonbinary phylogenetic networks.

The asymptotic parameter is explicit: internal vertex count
q = l + 2r - 2, or cubic generator order m = q-l = 2r-2. This is the
fixed-leaf-set interpretation of the questions in Section 10 of van Iersel
and Moulton (2018), not a uniform distribution on an infinite collection.

## Finite reconstruction criterion

Let A be the x-deleted card and B the y-deleted card, x != y, both binary.
Delete y from A and x from B, remembering the new edge created by
suppressing the deleted leaf's parent. Suppose these double-deletion cores
are isomorphic, simple, and have no nonidentity automorphism fixing their
remaining terminal labels. Use their unique such isomorphism to identify
them with a single graph C. Let e_y and e_x be the remembered insertion
edges in C. If e_x != e_y, the only possible common reconstruction is C
with x and y inserted separately on these two edges.

Why this handles competitors outside the binary class:

1. A reconstruction of a binary card is obtained either by subdividing an
   edge and attaching the missing leaf, or by directly attaching the leaf
   to an existing degree-three vertex. The latter creates one degree-four
   vertex. For the other card to be binary too, this vertex must be adjacent
   to both x and y. Both cards then have the same insertion edge in C.
2. In a binary reconstruction, if x and y share a parent, their two cards
   again give the same insertion edge. The same happens if their two
   parents are adjacent: the parent-to-parent path collapses to one edge.
3. Consequently distinct insertion edges force two different, nonadjacent
   degree-three parents. The two deletions commute locally, and the
   reconstruction is exactly the two independent edge insertions described
   above. Rigidity makes the identification of C unique.

When C itself is a binary phylogenetic network with at least three leaves,
the criterion is sharp. If the insertion edges coincide, there are exactly
four compatible isomorphism classes: the two linear orders of x and y on
the common edge, a cherry attached by one subdivision vertex, and a common
degree-four parent. Rigidity keeps the two linear orders inequivalent.

An independent exact adjacency/backtracking check on the asymmetric Frucht
cubic graph with five distinct leaf attachments enumerated every possible
binary edge insertion and nonbinary vertex attachment. All ten leaf-card
pairs had one compatible isomorphism class. The same-edge instance had
exactly the four classes above. This is a diagnostic check, not the proof.

Simplicity is included to avoid silently treating parallel-edge permutations
as trivial automorphisms. A broader incidence-rigidity version should also
hold, but it is not needed for the proposed asymptotic application.

A useful sufficient condition is an asymmetric simple cubic generator G
with distinct generator edges carrying all leaves. Removing two leaves
leaves a subdivision of G decorated by the remaining labels. Every
automorphism descends to G, hence is trivial, and the missing leaves have
different insertion edges. Every leaf pair therefore reconstructs.
For m sufficiently large there are at least two available generator edges
on which any one missing leaf can be placed. These placements are
inequivalent because G is asymmetric, proving the lower bound of two.

## Exact random-model transfer

Work first with labelled internal vertices: q internal vertices of degree
three and l fixed labelled vertices of degree one. The configuration model
has 3q+l stubs. Let E be the event that all leaf stubs meet distinct internal
parent vertices and no edge joins two parent vertices (including a loop at
one parent). A union bound gives P(E^c)=O_l(1/q).

Conditional on E, remove every leaf and suppress its parent. This gives
a uniform cubic pairing on m=q-l remaining vertices with an ordered
selection of l distinct pairing edges. This assertion is an exact
bijection: choose the ordered parent vertices, their three choices of
leaf stub, the cubic pairing, the ordered distinct insertion edges, and
the two orientations at each inserted parent. The multiplicative choices
are independent of the cubic pairing, so the reduced pairing is uniform.
In fact, writing (a)_l for a falling factorial, the number of E-pairings is

  (q)_l * 3^l * 2^l * (M)_l * (3m-1)!!.

The total number of pairings is (3q+l-1)!!. Their ratio is 1+O_l(1/q),
which also proves the asserted high probability without an informal
conditioning or contiguity step.

Let S be simplicity of the original configuration graph and S0 simplicity
of the cubic reduction. On E, S0 implies S. If S holds while S0 fails,
at least one of the l marked edges belongs to a loop or parallel-edge
defect of the reduced pairing. The expected number of edges in such
defects is O(1) for cubic pairings, so
P(S and not S0 and E)=O_l(1/q).
The standard cubic simplicity limit P(S0)->exp(-2)>0 therefore gives
P(S)->exp(-2), and conditional on S the event E and S0 has probability
1-o(1).

Conditional on E and S0, the reduced graph is a uniform simple labelled
cubic graph. Such a graph is asymmetric and three-connected with
probability 1-o(1). Hence, uniformly among all labelled simple graphs
with the stated degree sequence, with probability 1-o(1) the graph comes
from an asymmetric three-connected cubic generator with distinct leaf
insertion edges. These graphs satisfy the original phylogenetic-network
definition: contracting the unique blob gives the star on X. Thus
conditioning on being a phylogenetic network changes no probability-one
conclusion.

It is not enough to transfer merely the probability of asymmetry to
uniform isomorphism classes. McKay--Wormald (1984), Corollary 3.7, gives
the stronger E(|Aut(G)|-1)=o(1) for bounded degree sequences with fixed
many degree-one vertices and no degree-two vertices. The subgroup fixing
each leaf label has no larger excess. Conditioning on networks preserves
this expectation bound because networks already have probability 1-o(1).

If L is the set with labelled internal vertices and U its quotient under
the q! internal permutations, Burnside/orbit-stabilizer gives

  |U_bad|/|U| = E_L[|Aut_X(G)| 1_bad] / E_L[|Aut_X(G)|]
             <= P_L(bad) + E_L[|Aut_X(G)|-1] = o(1).

This proves the exact uniform leaf-labelled isomorphism-class statement;
it is not merely a theorem about a convenient random generator model.

## Literature and repository audit

- Original question: van Iersel and Moulton, SIAM J. Discrete Math. 32
  (2018), 2047--2066, DOI 10.1137/17M1111930, Section 10.
  Their fixed-level result, decomposable-network result, and level-four
  result are already known and are not claimed here.
- Erdős, van Iersel, Jones (2019), DOI 10.1007/s00285-019-01405-9,
  constructs nonreconstructible networks but does not settle this
  fixed-leaf asymptotic question.
- McKay and Wormald, Automorphisms of random graphs with specified
  vertices, Combinatorica 4 (1984), 325--338, DOI 10.1007/BF02579144.
  Primary scanned PDF inspected, especially Corollary 3.7 and the
  orbit-counting discussion on pp. 336--338:
  https://users.cecs.anu.edu.au/~bdm/papers/AutomSpecDeg.pdf
- Bollobás (1980), A Probabilistic Proof of an Asymptotic Formula for
  the Number of Labelled Regular Graphs, European Journal of Combinatorics
  1, 311--316, DOI 10.1016/S0195-6698(80)80030-8, supplies the cubic
  pairing simplicity limit.
- Wormald (1981), The asymptotic connectivity of labelled regular graphs,
  Journal of Combinatorial Theory B 31, 156--167,
  DOI 10.1016/S0095-8956(81)80021-4, supplies asymptotic three-connectivity
  for simple cubic graphs. These are existing random-graph inputs, not
  new results to be claimed.
- Luks (1982), Isomorphism of Graphs of Bounded Valence Can Be Tested
  in Polynomial Time, Journal of Computer and System Sciences 25, 42--65,
  DOI 10.1016/0022-0000(82)90009-5, gives a polynomial-time implementation
  of the rigid-core criterion using bounded-degree coloured isomorphism
  and automorphism tests. Primary manuscript:
  https://ix.cs.uoregon.edu/~luks/iso.pdf
- Current all-state GitHub PR searches for rows .6 and .7 returned no
  matches. Root's full historical branch/PR audit also found no prior
  work on these rows; generic old research ledgers are being refreshed.
- Web searches for leaf-reconstruction number with asymptotic, random
  regular, asymmetric, automorphism, and McKay--Wormald terms found no
  previous version of the proposed result. This is a search result, not
  a priority guarantee.

## Remaining work before claiming a package

Independently review the finite criterion, configuration-model bijection,
and the exact hypotheses of the cited asymmetry theorem. Formalization
must state literature inputs explicitly and must not assume the desired
reconstruction property in a geometric chart or generic relation.
