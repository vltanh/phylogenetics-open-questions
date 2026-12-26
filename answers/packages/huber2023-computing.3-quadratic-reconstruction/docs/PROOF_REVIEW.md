# Quadratic reconstruction: mathematical review notes

Source: Huber–Moulton–Spillner, DOI 10.7155/jgaa.00633. Use exactly NC1–NC5,
the source partial order, its Hasse graph D, and its one-sided-cycle completion N.
For a pair p write S_p,H_p,C_p=S_p∪H_p. Pairs have nonempty S and disjoint S,H.

## Algorithm

1. Sort pairs in decreasing lexicographic order (|S|,|H|), using two stable
   counting-sort passes (or quadratic insertion sort, still O(n²) because M≤3n−2).
2. Maintain last[x], initially empty. At p choose any x∈S_p, set a(p)=last[x],
   then set last[y]=p for every y∈S_p. This constructs a rooted tree T with
   edges a(p)→p for nonroot p.
3. For each p with H_p nonempty, if H_a(p)=H_p mark a(p) nonminimal. Group the
   unmarked nonempty-H pairs by H; call each group's list F_H.
4. For a head h=(H,∅) with F_H nonempty, its Hasse parents are exactly F_H.
   Other vertices keep their T parent. In the final completed graph, keep the
   T edge a(h)→h when |F_H|=1 and delete it when |F_H|=2. Add all F_H→h edges.
   The labels/root are exactly the source ({x},∅) and (X,∅).

## Strict-set chains and scan

For distinct p,q whose strict sets intersect, NC4 excludes the two disjoint
alternatives. Thus p<q or q<p. In either comparison the source clause
C_p⊆H_q is impossible, as a shared strict taxon would lie in S_q∩H_q.
Therefore a comparison has S_p⊆S_q. If these strict sets have equal size they
are equal; then the only possible increasing comparison has H_p=∅ and
H_q≠∅. Consequently the source order on a taxon's strict-set chain is exactly
the lexicographic order (|S|,|H|). Ties never occur on one such chain.

Every p other than (X,∅) has a strict-set ancestor (X,∅). The least such
ancestor is independent of which x∈S_p is used: any candidate containing one
strict taxon and above p must contain all S_p. These ancestors form a chain,
so their least element is common to every x. Thus the last[x] pointer is the
nearest strict-set ancestor a(p).

## Cover characterization

Write A(p,q) for p<q and S_p⊆S_q (a strict-set comparison), and Next(p,q) for
A(p,q) with no intermediate A-comparison. A head is p=(H,∅) for a nonempty
fibre of pairs q with H_q=H.

**Claim:** If p is not a head, its unique Hasse parent is a(p). If p is a
head (H,∅), its Hasse parents are exactly the inclusion-minimal S_q in the
H-fibre.

If p<q uses C_p⊆H_q, NC3 supplies h=(H_q,∅). Unless p=h, this gives
p<h<q. Hence any cover of that type is a head-to-fibre cover. For h=(H_q,∅),
every r satisfying h<r<q has H_r=H_q and S_r⊊S_q: the other two source-order
clauses contradict nonempty H_q and disjointness. Thus the fibre minima are
exactly these covers.

If p<q is a strict-set comparison and p is a head, pick r in its fibre. Then
p<r<q. To see r<q, NC4 compares them because C_r and C_q share S_p; their H
sets differ, and q<r is impossible by disjointness or by p≠q. Therefore a
head has no strict-set cover.

Conversely suppose Next(p,q) and p is not a head. An intermediate r in the
full source order is impossible. If p<r is a strict-set comparison, r<q
must also be a strict-set comparison (the H_q clause would put nonempty
S_p in S_q∩H_q). If p<r instead uses C_p⊆H_r, set h=(H_r,∅). The non-head
hypothesis gives p<h<r<q. Also h<q is a strict-set comparison: otherwise
S_p would again meet both S_q and H_q. Thus h is an intermediate strict-set
ancestor, a contradiction.

## Fibre minima and completing missing arcs

For pairs in one nonempty-H fibre, an order interval between them stays in
that fibre: if p<r<q and H_p=H_q=H≠∅, the source-order clauses force H_r=H
and S_p⊊S_r⊊S_q. Consequently a pair q is nonminimal in its fibre exactly when
some p in that fibre has a(p)=q. This proves the marking pass.

NC4 makes distinct minimal S sets disjoint. NC5 forbids three of them. Hence
F_H has one or two elements. By source Lemma17 these are the ends of at most
two side paths, with a common start u. The source algorithm adds u→(H,∅)
exactly in the one-side case. That start u equals a((H,∅)): the first
strict-set ancestor of the head is above every pair in its H-fibre, and any
strict-set ancestor of the head must be above those side paths. Conversely
the side-path start has H⊆S_u. Therefore the proposed completion is literally
the source graph N(S), not merely a graph isomorphic to its Hasse diagram.

For a completely formal augmentation bridge, define OutsideNext(p,u) to mean
p<u, H_u≠H_p, and no r with p<r<u and H_r≠H_p. For H_p≠∅ and h=(H_p,∅),
OutsideNext(p,u) iff Next(h,u). The forward direction: a minimal outside-H
ancestor cannot use C_p⊆H_u, because (H_u,∅) is an earlier outside-H ancestor.
It therefore contains C_p in S_u, hence H_p⊆S_u. Every strict-set ancestor of
h lies above p, so minimality yields Next(h,u). For the reverse direction,
any proposed earlier outside-H ancestor r either contains C_p in S_r, or has
the intermediate head (H_r,∅); either produces a strict-set ancestor of h
below u. This establishes the exact source augmentation without assuming its
start vertex.

## Complexity and scope

Reading/cardinalities/trie grouping cost O(Mn). Sorting costs O(M+n) with
counting sort; the pointer scan has exactly Σ_p |S_p|≤Mn writes. Marking,
finding at most two minima per H, and emitting arcs take O(M+n) further work.
Thus reconstruction is O(Mn+M+n), hence O(n²) by the source's sharp M≤3n−2.
Replacing its cubic Hasse step yields O(t n²) time and O(t n²) memory for the
same majority consensus, with unchanged thresholds 1/2 and 2/3.

Theorem12/Theorem19 of the source already prove that its canonical N(S) is a
compressed 1-nested graph and that its actual descendant/dominator encoding
is S. These are credited background reconstruction theorems, not new axioms.
The new formal target is equality of the actual constructed arc relation to
that explicit canonical arc relation, together with the exact scan/minima
identities and operation bounds. No anonymous network oracle is introduced.

The independent checker recomputes both source and scan graphs and then
recomputes their actual leaf descendant and dominator sets. It additionally
observes that T is the full vertex dominator tree; that observation need not
be promoted to a paper theorem unless its formal proof is added.
