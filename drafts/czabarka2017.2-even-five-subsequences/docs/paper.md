# An exact balance certificate for five-leaf even-tree counts and optimality at every finite host size

*Research draft — November 30, 2026. Partial result with a locally verified Lean proof.*

## Abstract

The finite even-tree conjecture (Czabarka, Székely and Wagner, 2017) asks whether the most balanced rooted binary tree \(E_n\) maximizes the number of leaf-induced copies of \(E_k\) at every finite host size \(n\ge k\). We prove the complete five-leaf case for every finite host size, including equality classifications, using sharp finite bounds first obtained on two infinite subsequences. The all-k conjecture remains open.

## 1. Statements

Let \(T\) be any rooted binary tree with \(n\) leaves. Let \(q_5(T)\) count the five-subsets inducing \(E_5\), whose root has subtrees of leaf counts \(2,3\). Set
\[
P(n)=n(n-1)(n-2)(n-4)(7n-11)/1260,
\quad
G(a,b)=ab(a-b)^2(7(a+b)-27)/252.
\]

**Theorem A (exact energy).** For every rooted binary \(T\),
\[
P(|T|)-q_5(T)=\sum_{v\text{ internal}}G(a_v,b_v).
\]

**Theorem B (global envelope).** Every \(T\) with \(n\) leaves satisfies
\[
q_5(T)\le P(n)+n/63.
\]
Equality occurs precisely at \(n=3\cdot 2^h\) and at a tree whose every node with at least 4 descendants has equal-size children, terminating at the unique three-leaf shape. Thus there is one maximizing unlabelled shape at each of these sizes.

**Theorem C (powers of two).** If \(n=2^h\), \(h\ge2\), then
\[
q_5(T)\le P(n)=q_5(E_n).
\]
Equality holds iff all nodes with at least 8 descendant leaves have equal-size children. The four-leaf terminal subtrees may have either binary rooted shape. The number \(A_h\) of unlabelled maximizing shapes follows \(A_2=2\), \(A_{h+1}=A_h(A_h+1)/2\).

## 2. Exact polynomial identity

For children \(L,R\) of sizes \(a,b\), any inducing five-set lies entirely inside one child, or splits \(2+3\), or splits \(3+2\), with all three cases disjoint. Therefore
\[
q_5(T)=q_5(L)+q_5(R)
   +\binom a2\binom b3+\binom a3\binom b2.
\]
Replacing \(\binom z2=z(z-1)/2\) and \(\binom z3=z(z-1)(z-2)/6\) and factoring yields the polynomial identity
\[
P(a+b)-P(a)-P(b)-\binom a2\binom b3-\binom a3\binom b2
  =G(a,b).
\]
This holds over rationals for all positive integers \(a,b\), including \(a,b=1,2\). Subtract the five-count recurrence and induct on the rooted binary tree. At a leaf \(P(1)=q_5(\mathrm{leaf})=0\), proving Theorem A.

## 3. Sharp inequalities

The only negative gap is the three-leaf \(1+2\) split:
\[
G(1,2)=G(2,1)=-1/21.
\]
At \(a=b=1\), \(G=0\). For \(a+b\ge4\), the factor \(7(a+b)-27>0\), so \(G(a,b)\ge0\), with equality iff \(a=b\).

For \(a+b\ge5\) and \(a\ne b\), use \(ab\ge a+b-1\), \((a-b)^2\ge1\), and \(7(a+b)-27\ge8\):
\[
G(a,b)\ge\frac{2(a+b-1)}{63}>\frac{a+b}{63}.
\tag{1}
\]

Define \(\mathcal E(T)=P(|T|)-q_5(T)\). Induction gives the universal bound \(\mathcal E(T)\ge-|T|/63\). At one and two leaves the energy is 0, and at three leaves it is \(-1/21=-3/63\). At four or more leaves the two child inequalities and \(G\ge0\) establish the induction. Equality requires an equal split at every internal node with at least four descendants, and equality in both children; the only terminal equality case is the three-leaf shape. Repeating equal splits gives precisely \(E_{3\cdot2^h}\), proving Theorem B.

For \(n=4\), every \(q_5(T)=0=P(4)\), and both rooted four-leaf shapes maximize. Inductively suppose all \(2^h\)-leaf trees satisfy \(q_5(T)\le P(2^h)\). For a \(2^{h+1}\)-leaf root with two equal-size children, use the inductive bounds and \(G(a,a)=0\). Equality requires both children to be optimal. For an unequal split, (1) and the universal energy bound on each child imply
\[
\mathcal E(T)>\!-\frac{a+b}{63}+\frac{a+b}{63}=0,
\]
so the root cannot attain \(P(2^{h+1})\). The balanced host attains it by induction. This proves Theorem C and its complete equality description.

The universal correction is necessary: \(q_5(E_6)=6\), whereas \(P(6)=124/21\).

## 4. Scope and checks

The full all-\(k\) conjecture is not proved. The all-\(n\) result for the fixed pattern \(E_5\) is proved in [the new section](all-size-e5-theorem.md). The induced four-leaf instance follows earlier rooted-quartet index work (2019). The asymptotic limit inducibility \(I(E_5)=2/3\) was known in 2017 and is distinct from these finite host-size statements.

Independent exact dynamic programming confirms the extremal values for 1–500 leaves, and an independent shape enumerator checks all shapes through 18 leaves. These support but do not prove the infinite claims. The Lean build and axiom audit passed for the 14 public theorems and their 14 Solution counterparts. The Lean equality predicates concern ordered trees, and the paper explains how to descend to unordered shapes.

### References

- Éva Czabarka, László A. Székely, Stephan Wagner (2017), *Inducibility in Binary Trees and Crossings in Random Tanglegrams*, SIAM J. Discrete Math. 31(3), 1732–1750, [DOI 10.1137/16M1060741](https://doi.org/10.1137/16M1060741).
- Tomás M. Coronado, Arnau Mir, Francesc Rosselló, Gabriel Valiente (2019), *A balance index for phylogenetic trees based on rooted quartets*, J. Math. Biol. 79, 1105–1148, [DOI 10.1007/s00285-019-01377-w](https://doi.org/10.1007/s00285-019-01377-w).
- *Getting to the root of the problem: sums of squares for limits of trees* (2025), Math. Programming, [DOI 10.1007/s10107-025-02305-1](https://doi.org/10.1007/s10107-025-02305-1).


---

## 5. All host sizes (full k=5 case)

The finite optimality theorem for **every n** is proved in [the companion proof](all-size-e5-theorem.md). The argument uses the same exact split energy identity, proves \(\mathcal E(E_n)\le n^3/108\), and shows that a nonbalanced root split at n≥7 has strictly greater energy than \(E_n\). The cases n≤6 are computed exactly. Equality holds precisely when every subtree of size at least five splits in child leaf counts differing by at most one. The full conjecture for other patterns \(E_k\) remains open.
