# Complete finite optimality for the even five-leaf pattern (all host sizes)

**Mathematical status:** Claimed theorem, pending independent peer review. **Question status:** Partial: the original Czabarka–Székely–Wagner conjecture concerns all even patterns \(E_k\), and only the \(k=5\) case is settled here.

## Theorem

Let \(E_n\) be the recursively balanced rooted binary tree on \(n\) leaves, and \(q_5(T)\) the number of induced copies of the even five-leaf rooted tree \(E_5\) (root split \(2+3\)). For **every** rooted binary tree \(T\) on \(n\ge1\) leaves,

\[
q_5(T)\le q_5(E_n).
\]

Equality holds if and only if, at every internal vertex with at least five descendant leaves, the two child subtrees have leaf counts differing by at most one. Subtrees of size four may be unbalanced. Thus, among unlabelled tree shapes, the extremizers are exactly the recursively balanced shapes with arbitrary four-leaf terminal shapes. For \(n<5\), every tree has zero copies and equality is automatic.

## Proof with a quantitative certificate

Recall the exact energy identity already proved in the accompanying manuscript. For
\[
P(n)=\frac{n(n-1)(n-2)(n-4)(7n-11)}{1260},\quad
G(a,b)=\frac{ab(a-b)^2\{7(a+b)-27\}}{252},\quad
\mathcal E(T)=P(|T|)-q_5(T),
\]
one has
\[
\mathcal E(T)=\mathcal E(L)+\mathcal E(R)+G(|L|,|R|)
\quad\text{and}\quad
\mathcal E(T)\ge-|T|/63.
\]

Let \(B(n)=\mathcal E(E_n)\). We first establish
\[
\boxed{B(n)\le n^3/108\qquad\text{for every }n\ge1.}\tag{A}
\]
Use induction on \(n\). The case \(n=1\) is immediate. If \(n=2k\), the root split is \(k+k\), with \(G(k,k)=0\); induction gives \(B(n)=2B(k)\le 2k^3/108\le n^3/108\). If \(n=2k+1\), \(k\ge1\), its split is \(k+(k+1)\). Since
\[
k^3+(k+1)^3=\frac{n^3+3n}{4},\quad
G(k,k+1)=\frac{(n^2-1)(7n-27)}{1008}\le\frac{n^3-n}{144},
\]
we have
\[
B(n)\le \frac{n^3+3n}{432}+\frac{n^3-n}{144}=\frac{n^3}{108},
\]
proving (A). The second estimate uses only \(7n-27\le7n\) and \(n^2-1\ge0\).

Now suppose a root split \(a+b=n\) has \(|a-b|\ge2\). The elementary exact identity
\[
\boxed{ab(a-b)^2-(n^2-4)=(ab-1)\bigl((a-b)^2-4\bigr)\ge0}\tag{B}
\]
follows from \((a+b)^2=(a-b)^2+4ab\). When \(n\ge7\), its nonnegative factors and \(7n-27>0\) imply
\[
G(a,b)\ge\frac{(n^2-4)(7n-27)}{252}.
\]
But for every \(n\ge7\) the latter is strictly greater than \(n^3/108+n/63\), because the difference is
\[
\frac{14n^3-81n^2-96n+324}{756}
=\frac{(n-7)(14n^2+17n+23)+485}{756}>0.\tag{C}
\]
The universal energy lower bound for the two children therefore gives
\[
\mathcal E(T)\ge -n/63+G(a,b)>n^3/108\ge B(n).
\tag{D}
\]
Thus **every nonbalanced root split at size \(n\ge7\) is strictly suboptimal**, independently of the shapes of its children.

At a root split with \(|a-b|\le1\), the two child sizes coincide, up to order, with those of \(E_n\). By strong induction on \(n\), each child's energy is at least that of the even tree of its size; the root gap \(G(a,b)\) is identical on both sides. Therefore \(\mathcal E(T)\ge B(n)\), with equality if and only if both children attain their respective maxima.

The initial sizes are checked directly from the inducing-set recurrence:

- At \(n\le4\), every tree has \(q_5=0\), so every shape is an extremizer.
- At \(n=5\), the root split \(2+3\) gives \(q_5=1\), while \(1+4\) gives \(0\).
- At \(n=6\), the root splits \(3+3\), \(2+4\), and \(1+5\) have maxima \(6,4,1\), respectively.

This establishes both the inequality and the recursive equality characterization for every \(n\). ∎

## Exact finite checks and implications

An independent program computes the optimum over **all** root splits via dynamic programming and compares it with the count of the recursively even tree for every \(1\le n\le2000\). It also compares the complete set of maximizing root-split sizes at each \(5\le n\le2000\) against the single balanced split, and enumerates all tree shapes through \(n=18\). This testing is independent of the analytic proof and is not a substitute for the unrestricted theorem.

The theorem resolves the full **\(k=5\)** special case of the 2017 finite even-tree conjecture. It does not prove the **\(k\ge6\)** cases, nor any statement about general rooted patterns. The established asymptotic inducibility \(I(E_5)=2/3\) is not a new result here. See the accompanying prior-work audit and 2025 tree-limits reference.
