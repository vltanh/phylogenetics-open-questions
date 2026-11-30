# Finite even-tree conjecture: full five-leaf special case for all sizes

**Question:** \`czabarka2017.2\` from Czabarka–Székely–Wagner (2017). **Status: Partial.**

For a rooted binary tree \(T\) with \(n\) leaves, let \(q_5(T)\) count five-leaf subsets inducing the balanced five-leaf tree with root split \(2+3\). Put

\[
P(n)=\frac{n(n-1)(n-2)(n-4)(7n-11)}{1260}.
\]

The proposed **exact split-energy certificate** is

\[
P(n)-q_5(T)=\sum_{v\text{ internal}}
  \frac{a_v b_v(a_v-b_v)^2(7(a_v+b_v)-27)}{252},
\]

where \(a_v,b_v\) are the leaf counts of the two children of \(v\).

**Claimed consequences:**

- Every tree has \(q_5(T)\le P(n)+n/63\). Equality occurs precisely for the balanced tree shape \(E_{3\cdot 2^h}\), \(h\ge0\).
- When \(n=2^h\), \(h\ge2\), every tree has \(q_5(T)\le P(n)=q_5(E_n)\). Equality holds precisely when each node having at least 8 descendant leaves splits equally. Four-leaf terminal shapes need not be balanced (2 extremizers at \(n=4\), 3 at \(n=8\), 6 at \(n=16\)).
- When \(n=3\cdot2^h\), \(q_5(T)\le q_5(E_n)=P(n)+n/63\), with unique unlabelled maximizing shape.

**New stronger theorem: (q_5(T)le q_5(E_n)) for every finite (n)**, with equality exactly for trees whose nodes of size at least five split as evenly as possible. See [the full proof](docs/all-size-e5-theorem.md). This settles k=5 for *every host size*; the all-k question remains open.

The [mathematical proof](docs/paper.md) shows the exact polynomial identity, the three-leaf exceptional negative gap, the inductive inequality, and the equality classification. [Finite checker](checks/verify.py) independently enumerates 56,011 rooted binary shapes at 18 leaves and computes optimal counts through 2000 leaves.

The Lean proofs are **source-reviewed, uncompiled drafts**; no elaboration, kernel checking, executed axiom audit, Comparator, NanoDa or Palomar acceptance is claimed. See [submission notes](SUBMISSION.md). This PR's text checkpoint is independently readable; an updated 5-page LaTeX/PDF manuscript and zipped source package were also assembled as conversation artifacts.

The \(k=4\) finite case is known from the rooted quartet index work of Coronado et al. (2019) and is not claimed as new. The earlier asymptotic \(I(E_5)=2/3\) is known and different from our finite subsequence statements.

**Prior work:** [Czabarka et al. (2017)](https://doi.org/10.1137/16M1060741); [Coronado et al. (2019)](https://doi.org/10.1007/s00285-019-01377-w); [tree-limit SOS (2025)](https://doi.org/10.1007/s10107-025-02305-1). Repository search found no previous work on this row; novelty is subject to external review.
