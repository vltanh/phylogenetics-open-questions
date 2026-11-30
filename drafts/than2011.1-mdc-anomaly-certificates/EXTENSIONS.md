# Extensions: polynomial regions and arbitrary-size MDC traps

This supplement to [the main manuscript](docs/paper.md) preserves two mathematical strengthenings that are **not claimed to be fully formalized in Lean**. The finite five-taxon theorem and scalar robustness lemmas are in the main manuscript and Lean draft; the arguments below are hand proofs and independent computational checks.

Use the main manuscript's notation: `S=(((a,b),(c,d)),e)`, `R=(((a,b),d),(e,c))`, and internal survival parameters `x,y,z` for clusters `ab,cd,abcd`. The witness is `(7/10,99/100,9/10)`. Its nonlocal improvement is `gamma=651578183/60000000000`, and its least local NNI margin is `eta=1668441817/60000000000`, so `0<gamma<eta` and `gamma<1`.

## 1. Exact polynomial obstruction region


For arbitrary `0<x,y,z<1`, define

\[
\begin{aligned}
A={}&xyz^6+8xyz^3-30xy-108x+12yz^3+72y+108,\\
B={}&xyz^6+8xyz^3-30xy+12xz^3+72x-108y+108,\\
C={}&19xyz^6+20xyz^3-108xyz-60xy+90xz^3+270xz-360x\\
 &+120yz^3+90yz+540z-540,\\
D={}&19xyz^6+20xyz^3-108xyz-60xy+120xz^3+90xz\\
 &+90yz^3+270yz-360y+540z-540,\\
E={}&19xyz^6-40xyz^3-108xyz+150xy+30xz^3+180xz-360x\\
 &+120yz^3+270yz+540y+360z-1080.
\end{aligned}
\]

The six NNI gaps are `A/108,A/108,B/108,B/108,−C/540,−D/540`; the gap for `R` is `−E/540`. These expressions follow by applying the preceding finite recursion with symbolic `x,y,z` and collecting coefficients. Thus the exact region in which `S` is a strict NNI local minimum and this particular `R` beats it is

\[
A>0,\quad B>0,\quad C<0,\quad D<0,\quad E>0.
\]

This is a complete characterization of that specified obstruction region, not of the full MDC anomaly zone. The rational witness lies in its interior, so the example persists on an open set of positive branch lengths. The general symbolic identities are supplied as hand algebra and checked at rational points; only their specialization in Theorem 1 of the main manuscript is currently part of the Lean package.

## 2. Arbitrarily many taxa


**Proposition E1 (arbitrary-size obstruction; hand proof).** For every `n≥5` there is a binary rooted `n`-taxon species tree with strictly positive finite internal branch lengths that is a strict NNI local minimum of its expected MDC score but is not a global minimum.

**Proof.** Theorem 1 treats `n=5`. For `n≥6`, replace leaf `e` by any fixed rooted binary tree `K` on `m=n−4` leaves. All other leaves are unchanged. First consider the idealized gene distribution obtained by replacing `e` by the same `K` in every gene tree of `P`. Denote the expanded species tree by `S_K` and the expanded rival by `R_K`.

Every new cluster belonging to the block `K` is present in every gene tree and has expected extra-lineage weight zero. For a lifted core cluster, contracting `K` to `e` preserves the number of maximal contained gene subtrees. Therefore the expected costs of `S_K` and `R_K` equal the original costs, and `R_K` still improves on `S_K` by `γ`.

An NNI on `S_K` has one of two forms. If its changed cluster is a lifted core cluster, the move contracts to a core NNI and has the corresponding positive gap from Theorem 1. Otherwise the move replaces a block cluster `B` by a cluster incompatible with `B`. Every gene tree contains `B`, and therefore no gene tree can contain the replacement cluster. Its number of maximal contained subtrees is at least two, so its extra-lineage weight is at least one. The removed block cluster has weight zero. Since an NNI changes exactly one cluster, its score increases by at least one. Hence every NNI gap in the idealized distribution is at least `min(η,1)>γ`.

It remains to realize the obstruction with finite branch lengths. Give each of the `m−1=n−5` new internal edges in the block, including its stem edge, a common length `L>0`. Let `q=e^(−L)`. Let `E_good` be the event that each intended pair of block lineages coalesces within its ancestral block edge, proceeding from the leaves upward. Conditional on success below an edge, exactly two lineages enter that edge, and the success probability is `1−q`. Therefore

\[
\Pr(E_{\rm good})=(1-q)^{n-5},\qquad
\delta=\Pr(E_{\rm good}^{c})\le(n-5)q.
\]

Conditional on `E_good`, one lineage representing the fixed block enters the unchanged core tree. The independent population coalescent processes above the block give exactly the idealized distribution. Thus the actual distribution is a mixture of the idealized distribution, with weight `1−δ`, and a residual distribution, with weight `δ`.

For any pair of rooted `n`-taxon gene and species trees, the DC cost lies in `[0,M_n]`, where

\[
M_n=\frac{(n-1)(n-2)}2.
\]

To see the upper bound, each cluster of size `a` contributes at most `a−1`. The sum over proper internal clusters is maximized by a caterpillar, giving `1+⋯+(n−2)`. Alternatively, induction at a root split of sizes `a,b` yields an excess of `−(a−1)(b−1)` relative to this bound. Consequently every score difference lies in `[−M_n,M_n]`.

Choose the explicit rational edge parameter

\[
q=\frac{\gamma}{4M_n(n-5)},\qquad
L=\log\frac{4M_n(n-5)}{\gamma}.
\]

Here `0<q<1`, so `L` is finite and strictly positive. The contamination error obeys

\[
2M_n\delta\le2M_n(n-5)q=\gamma/2<\gamma.
\]

Apply Lemma 2 to every NNI gap and to the gap `F(S_K)−F(R_K)`. They all remain positive. This proves the claim. ∎

The proof works for every binary topology of the replacement block, not just a comb. Its extension is quantitative: the required new edge length grows logarithmically in the displayed polynomial bound in `n`. The branch lengths of the five-taxon core stay fixed. No independence between clade indicators is assumed.
