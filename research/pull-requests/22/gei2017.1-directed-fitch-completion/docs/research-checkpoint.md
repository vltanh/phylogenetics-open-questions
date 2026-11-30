# Directed Fitch arc completion: research checkpoint

**29 November 2026: finite reduction and approximation transfer verified in
core Lean 4.37.0-rc1.** All seven proof modules and eight independent Solution
claims compile; the whole-library audit covers 191 declarations and uses only
standard Lean axioms. The eight Challenge holes are intentional. The normal
sandboxed comparator stopped before compilation with the host's NETLINK_ROUTE
permission error; no comparator/NanoDa acceptance is claimed. The original
three-part catalogue question is only partially settled: arc addition here,
with deletion and editing remaining open.

## Question and strengthened reduction

This concerns **gei2017.1**, specifically minimum unweighted **arc addition** to
obtain a directed Fitch graph. Arc deletion and arbitrary editing are not settled.
Use the original convention: `x -> y` iff the path from `lca(x,y)` to `y`
contains a 1-edge.

Let T be a tournament on n original vertices, p its minimum feedback vertex set
size, and M>0. Form A_M(T) by adjoining the transitive tournament
`a_0 -> a_1 -> ... -> a_(M-1)`, with every original pointing to every new vertex.
**The input A_M(T) is itself a tournament.** This supersedes the initial research idea using a bidirected new clique.
All final Lean definitions and proofs use the stronger transitive-anchor input.

Writing B=n^2, the verified finite inequalities are

    M p <= optimum_arc_additions(A_M(T)) <= M p+B.

The upper residual can be sharpened to n(n-1)/2; B=n^2 suffices for the
core-Lean arithmetic.

### Explicit forward tree

Choose a transitive subset S of n-p original vertices, order it topologically,
and append all M new vertices in their order. Realize this ordered list by a
rooted caterpillar: successive pendant leaves have edge label 0, spine edges
have label 1, and the final leaf has incoming edge label 1. This realizes exactly
the forward arcs of the ordered list. Attach each original vertex outside S
as a separate root child with label 1, and give the caterpillar branch an
entering edge labelled 1. Every outside vertex is now bidirectionally adjacent
to every other vertex. Omit the unnecessary common stem when no outside vertex
exists; degenerate one-leaf cases are handled directly.

Every input arc is preserved. Cross additions are precisely `a_i -> v` for
v outside S, exactly M p. There are no new-new additions and at most B
original-original additions. The construction uses a literal edge-labelled tree,
not an unproved graph characterization.

Equivalent prefix encoding: selected original v has address
`0^(r(v)+1) ++ [tag(v)]` and marked cut prefix `0^(r(v)+1)`. New a_i has address
`0^(R+1+i) ++ [tag(a_i)]` and marked cut prefix `0^(R+1+i)`, where R exceeds all
original ranks. Unselected originals have one-symbol positive-tag addresses,
which are themselves marked. All tags are distinct. Unary paths can be
contracted with the OR of their labels without changing any Fitch relation.

### Reverse extraction from every witness

For any leaf v of any 0/1-labelled tree, let c(v) be the node immediately below
the last 1-edge on the root-v path, or the root when there is none. Write C(v) for
its descendant leaf set. For x!=v,

    x -> v is absent iff x belongs to C(v).

For a fixed new anchor a, let S_a be the original vertices v with `a -> v`
absent in the completed graph H. Each c(v), v in S_a, is an ancestor of a;
these nodes lie on one path. If `u -> v` is an original tournament arc with
u,v in S_a, it remains in H, so u is not in C(v). This forces c(u) to be
strictly above c(v). Tree depth therefore strictly increases along every arc
of T[S_a], which is consequently acyclic/transitive.

Every `a -> original` arc was absent from the input. Row a thus contributes
exactly d_a=n-|S_a| additions and d_a>=p. These M rows are disjoint, so the
completion costs at least M p. Constructively, choose an anchor with the
fewest reverse additions; it yields a source feedback vertex set of size
`d_a <= total_cost/M`. No assumption that the unknown witness is a caterpillar,
semicomplete-forest representation, or the constructed witness is used.

### Decision consequence and size

Set M=n^2+1. For 0<=k<=n,

    T has a transitive subset of size >=k
    iff A_M(T) has a Fitch completion with <=M(n-k)+n^2 added arcs.

If the source is negative, every anchor has d_a>=n-k+1 and the completion costs
at least M(n-k+1), exceeding the budget. Equivalently,

    floor(optimum_arc_additions(A_M(T))/M) = p.

There are n+M=O(n^2) target vertices and O(n^4) explicit adjacency entries.
The reduction is polynomial. NP membership follows from the published
polynomial directed-Fitch recognition algorithm applied to a proposed added
arc set. Thus the resulting complexity corollary is NP-completeness **already on tournament
inputs**. Classical source hardness and complexity-machine conventions are
external cited facts, not Lean axioms.

### Approximation transfer

For arbitrary M, any completion of cost C gives a feedback vertex set of size
d<=C/M, while target optimum<=M p+B. For nontransitive T, p>=1. Choosing
M>=B/delta, for any fixed delta>0, therefore transfers a rho-approximation to
a source approximation of ratio at most rho(1+delta). Transitive source
instances are recognized directly. This is an approximation transfer with
arbitrarily small fixed loss. Published tournament-FVS hardness consequently
implies APX-hardness under approximation-scheme reductions and Unique-Games hardness below 2.
**Do not call this an L-reduction:** M depends on the source size. The finite extraction, upper bound, and integer-scaled approximation-ratio
inequality are all verified in Lean; source complexity and the conventional
polynomial approximation definitions are explicitly external.

## Literature verification

* Geiss, Anders, Stadler, Wieseke, Hellmuth (2018), *Reconstructing gene trees
  from Fitch's xenology relation*, J. Math. Biol. 77, 1459-1491:
  https://doi.org/10.1007/s00285-018-1260-8 . Original model, recognition and
  modification question.
* Hellmuth, Stadler, Thekkumpadan Puthiyaveedu, *Fitch Graph Completion*
  (2023/24): https://arxiv.org/abs/2306.06878 ; manuscript
  https://su.diva-portal.org/smash/get/diva2%3A1833238/FULLTEXT01.pdf . Partial
  relation satisfiability is polynomial, weighted confidence optimization
  NP-hard. Neither directly settles unweighted directed arc addition.
* Speckenmeyer, *On feedback problems in digraphs*, WG 1989 (1990), is the
  classical tournament-FVS source. Primary later verification: Mnich,
  Vassilevska Williams, Vegh, *A 7/3-Approximation for Feedback Vertex Sets in
  Tournaments*, ESA 2016, introduction:
  https://theory.stanford.edu/~virgi/fvsapprox.pdf . It explicitly records
  tournament-FVS NP-completeness, APX-hardness, and approximation-preserving
  Vertex-Cover hardness, including the Unique-Games barrier 2.
* *Indirect identification of horizontal gene transfer* (2021):
  https://doi.org/10.1007/s00285-021-01631-0 . Its rs-Fitch hardness concerns
  colored undirected graphs, a different problem.

Searches did not locate an earlier theorem of unweighted directed Fitch
completion hardness on tournaments. This is a bounded search, not an exhaustive
publication-priority determination.

## Earlier metric-alignment attempts

For **wang1994.1**, Table 4 of Wang--Jiang uses a wildcard with cost 0 to both 0
and 1 but positive 0-to-1 cost. These precise entries violate triangle inequality.
Replacing the zero wildcard costs by fixed positive costs adds a dense-background
cost of quadratic size, while the bounded-degree MAXCUT source objective is
linear. That obstructs the direct L-reduction repair investigated here; it is
not a proof that no metric reduction exists.

For **bonizzoni2001.4/just2001.2**, replicated templates and a test string that
depends on the decision threshold obstruct an immediate approximation-preserving
conversion of the fixed-metric SP-alignment NP-hardness proof. No replacement
invariant was established. Subsequent metric/edit-median NP-hardness is
insufficient for the requested MAX SNP conclusion. These questions remain open.

Sources: Wang--Jiang author manuscript
https://www.cs.cityu.edu.hk/~lwang/research/rehard.pdf ; Bonizzoni--Della Vedova
https://doi.org/10.1016/S0304-3975(99)00324-2 ; de la Higuera--Casacuberta
https://doi.org/10.1016/S0304-3975(97)00240-5 ; Nicolas--Rivals
https://doi.org/10.1016/j.jda.2004.08.015 .
