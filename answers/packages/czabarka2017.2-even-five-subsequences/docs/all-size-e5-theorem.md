# Finite optimality of the even five-leaf pattern for every host size

**Five-leaf theorem.** The ordered-tree proof and its Solution targets pass the pinned Lean build.
This is progress on \`czabarka2017.2\`, whose full all-\(k\) conjecture
remains **Partial**.

For every rooted binary tree \(T\) with \(n\) leaves, the recursively even
tree \(E_n\) maximizes the number \(q_5(T)\) of induced five-leaf
trees of root shape \(2+3\):

\[
\boxed{q_5(T)\le q_5(E_n)\qquad(n\ge1).}
\]

**All equality cases:** every internal vertex with at least five descendant
leaves must have child leaf counts differing by at most one. The four-leaf
terminal subtrees are unrestricted. In particular the even tree is a
maximizer for every finite host size, but not always the unique one.

## Complete proof

Retain the exact polynomial certificate proved in the preceding draft:

\[
\mathcal E(T)=P(n)-q_5(T),\quad
P(n)=\frac{n(n-1)(n-2)(n-4)(7n-11)}{1260},
\]
\[
\mathcal E(T)=\mathcal E(L)+\mathcal E(R)+G(a,b),
\qquad G(a,b)=\frac{ab(a-b)^2(7(a+b)-27)}{252}.
\]

The earlier universal bound gives \(\mathcal E(T)\ge-n/63\). Write
\(B(n)=\mathcal E(E_n)\). We first show by induction that

\[
\boxed{B(n)\le n^3/108.}\tag{1}
\]

For \(n=1\), \(B(1)=0\). If \(n=2k\), the balanced split is \(k+k\), so
\(B(n)=2B(k)\le2k^3/108\le n^3/108\). If \(n=2k+1\), the split is
\(k+(k+1)\). Then
\[
k^3+(k+1)^3=\frac{n^3+3n}{4},\qquad
G(k,k+1)=\frac{(n^2-1)(7n-27)}{1008}
\le\frac{n^3-n}{144},
\]
and consequently
\[
B(n)\le\frac{n^3+3n}{432}+\frac{n^3-n}{144}
     =\frac{n^3}{108}.
\]

Now take a root split \(a+b=n\) with \(|a-b|\ge2\) and \(n\ge7\).
Because \(ab\ge1\) and \((a-b)^2\ge4\), the exact factorization
\[
ab(a-b)^2-(n^2-4)
=(ab-1)\bigl((a-b)^2-4\bigr)\ge0
\]
implies
\[
G(a,b)\ge\frac{(n^2-4)(7n-27)}{252}.
\]
But
\[
\frac{(n^2-4)(7n-27)}{252}
-\frac n{63}-\frac{n^3}{108}
=\frac{(n-7)(14n^2+17n+23)+485}{756}>0.
\]
Hence
\[
\mathcal E(T)\ge-\frac n{63}+G(a,b)
>\frac{n^3}{108}\ge B(n).
\tag{2}
\]
Thus **every nonbalanced root split at size at least seven is strictly
suboptimal**, regardless of its child shapes.

For \(n\le4\), every induced five-leaf count vanishes. At \(n=5\),
the splits \(2+3\) and \(1+4\) give counts \(1\) and \(0\).
At \(n=6\), the splits \(3+3\), \(2+4\), \(1+5\) give maximum
counts \(6,4,1\), respectively. Therefore the balanced root is
optimal, and necessary for equality, at sizes 5 and 6.

For \(n\ge7\), (2) forces a balanced root in any maximizer.
Its two child sizes agree (up to order) with those of \(E_n\). By
induction each child's five-leaf count is at most that of its even
counterpart. The root cross term
\(\binom a2\binom b3+\binom a3\binom b2\) is identical for both
trees, proving the inequality. Equality holds if and only if
both child trees are also maximizers. The base cases allow either
four-leaf shape, yielding exactly the stated recursive classification.
This completes the proof.

## Scope and validation

This closes the **\(k=5\)** special case for *all host sizes*, but not
the \(\forall k\) finite even-tree conjecture. The known \(k=4\) case
and the asymptotic value \(I(E_5)=2/3\) are credited to prior literature.
The original conjecture is still described as open in the 2025
tree-limits paper [DOI 10.1007/s10107-025-02305-1](https://doi.org/10.1007/s10107-025-02305-1).

An independent exact dynamic program verifies **all host sizes through
\(n=2000\)** and that the sole maximizing root split by size is the
balanced one at every \(n\ge5\) in this range; full unlabelled
tree-shape enumeration covers all \(n\le18\). The unrestricted Lean proof uses the rational recurrence and ordered tree
representatives. The local axiom audit passed for the public and Solution
declarations. Comparator and NanoDa validation are pending.
