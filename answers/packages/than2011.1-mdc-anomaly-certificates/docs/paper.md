# MDC anomalies can be invisible to every nearest-neighbor interchange

**Research draft — 29 November 2026.** Directed by The-Anh Vu-Le; developed with OpenAI Codex. This draft advances catalogue question `than2011.1`. It does not characterize the entire MDC anomaly zone. Its Lean proof scripts have not been compiled.

## Abstract

The minimum-deep-coalescence (MDC) anomaly zone is the parameter region in which a species tree fails to minimize its own expected reconciliation score. We exhibit a positive-length five-taxon species tree that is a strict local minimum under all six rooted nearest-neighbor interchanges, although another tree has smaller expected score. Both margins are exact rational numbers. Thus checking all immediate NNI neighbors cannot characterize MDC anomaly zones. We also prove exact scalar robustness lemmas used by a separate arbitrary-size construction. The accompanying Lean draft evaluates an explicit finite coalescent recursion rather than accepting a table of topology probabilities as hypotheses. Every numbered statement in this manuscript has a corresponding Lean statement. The continuous-time interpretation of the finite recurrence is derived in the text; a separate extension note contains the unformalized symbolic region and arbitrary-size tree construction.

## 1. Question and conventions

Than and Rosenberg (2011) proved MDC inconsistency for asymmetric four-taxon species trees and for every species-tree topology with at least five taxa. Their discussion asks for a general characterization of the anomaly zones. We address a narrower structural issue: must an anomalous species tree have a better-scoring rooted NNI neighbor? The answer is no, already for five taxa. A separate [extension note](../EXTENSIONS.md) supplies the hand argument for every larger order.

All trees are rooted, binary, and have one sampled gene lineage per species. An NNI at the edge between the root of `((A,B),C)` and its child `(A,B)` replaces that subtree by `(A,(B,C))` or `(B,(A,C))`. This definition applies also when the parent is the root. A rooted five-taxon tree has six such neighbors. Left-right order of children has no biological meaning.

For a gene tree $G$ and a candidate species tree $T$, write $\alpha(G,T)$ for its deep-coalescence cost. If $A$ is a proper nontrivial cluster of $T$, let $k_G(A)$ be the number of maximal subtrees of $G$ whose leaves lie in $A$. The standard reconciliation formula is

\[
\alpha(G,T)=\sum_{A\in\mathcal C(T)}(k_G(A)-1).
\]

Here $\mathcal C(T)$ excludes singleton clusters and the full leaf set. The same formula is unchanged if the full leaf set is included, since its summand is zero. For a gene-tree distribution $P$, let $F_P(T)=\mathbb E_P[\alpha(G,T)]$. We call $S$ anomalous for MDC if some $T$ has $F_P(T)<F_P(S)$, with $P$ generated on $S$ by the multispecies coalescent. This strict convention avoids questions about ties.

The cost decomposition and the pre-existing exact MDC algorithms are due to earlier work, notably Than and Nakhleh (2009). We do not claim either as new. The contribution in this manuscript is the exact local obstruction. The arbitrary-size strengthening is recorded separately in the extension note. The source search was targeted; this is a research draft, not a claim of exhaustive bibliographic novelty verification.

## 2. Exact five-taxon obstruction

Use labels $a,b,c,d,e$ corresponding to `1,2,3,4,0` in the code. Put

\[
S=(((a,b),(c,d)),e),\qquad R=(((a,b),d),(e,c)).
\]

The internal branches subtending $ab$, $cd$, and $abcd$ have lengths $-\log x$, $-\log y$, and $-\log z$, respectively, where

\[
(x,y,z)=(7/10,99/100,9/10).
\]

All three lengths are strictly positive and finite. Pendant lengths do not affect the topology distribution with one lineage per species. The ancestral population above the root is unbounded.

**Theorem 1 (finite exact obstruction).** For the multispecies coalescent distribution $P$ on this tree,

\[
F_P(S)=\frac{77934128183}{30000000000},\qquad
F_P(R)=\frac{155216678183}{60000000000}.
\]

Every rooted NNI neighbor $N$ of $S$ has strictly larger expected cost than $S$. The smallest neighbor gap is

\[
\eta=\frac{1668441817}{60000000000}>0,
\]

while the nonlocal improvement is

\[
\gamma=F_P(S)-F_P(R)=\frac{651578183}{60000000000}>0.
\]

In particular, $\gamma<\eta$ and $\gamma<1$.

### Exact computation and its probabilistic meaning

The calculation enumerates forests of gene subtrees. With $k$ available lineages, each pair merges at rate one and the total merger rate is $\lambda_k=k(k-1)/2$. For one specified ordered sequence of $r$ mergers, followed by no further merger during a branch of length $t$, its probability is

\[
H_{k,r}(q)=\sum_{i=0}^{r}
\frac{q^{\lambda_{k-i}}}{\prod_{0\le j\le r,\ j\ne i}(\lambda_{k-j}-\lambda_{k-i})},
\qquad q=e^{-t},\quad 0\le r<k.
\]

The empty product is one. To derive this formula, integrate the successive waiting-time densities for the specified pairs: the exponential factors have distinct rates $\lambda_k,\ldots,\lambda_{k-r}$, and every selected pair contributes rate one. Partial fractions of $\prod_{i=0}^{r}(s+\lambda_{k-i})^{-1}$ give the displayed sum. Equivalently, induction on $r$ follows by convolving with $\exp(-\lambda_k t)$. At $q=0$ the formula is its infinite-time limit; $0^0=1$. Only fully coalesced forests then have nonzero probability.

At a species node, combine the independent forests from the two children. On its ancestral branch, enumerate every number $r$ of mergers and every ordered pair sequence, multiplying by $H_{k,r}$. Duplicate final forests contribute additively. This is a finite recursion on the actual species tree. It generates all 105 rooted gene-tree topologies on five leaves, with strictly positive total weights summing to one. The implementation does not condition on the gene-tree topology being one of a selected list.

For each resulting gene tree compute the MDC cost by the maximal-subtree formula. Summing weighted costs gives the following complete neighbor comparison:

| Replaced species cluster / neighbors | Multiplicity | $F_P(N)-F_P(S)$ |
|---|---:|---:|
| Replace $ab$ by $acd$ or $bcd$ | 2 | $\frac{3554088319}{4000000000}$ |
| Replace $cd$ by $abc$ or $abd$ | 2 | $\frac{4580384957}{12000000000}$ |
| Replace $abcd$ by $abe$ | 1 | $\frac{1668441817}{60000000000}$ |
| Replace $abcd$ by $cde$ | 1 | $\frac{2917713939}{20000000000}$ |

Every entry is positive. Subtracting the two displayed expected scores gives $\gamma$, proving Theorem 1. The exact Python checker also computes MDC by an independent least-common-ancestor path reconciliation, and checks all $105^2$ gene/candidate pairs against the maximal-subtree implementation. The finite Lean proof draft uses the same explicitly defined forest model and proves the arithmetic by kernel reduction, without a precomputed probability table or additional axioms. Its scripts have not been compiled, so those are proof drafts rather than a kernel-verification claim.

## 3. Quantitative robustness

**Lemma 2 (mixture margin).** Suppose an expected cost difference equals $a$ under a reference distribution and $b$ on a contaminating component, with $g\le a\le M$ and $-M\le b$. If the contamination mass is $d\ge0$ and $2Md<g$, then

\[
(1-d)a+db>0.
\]

Indeed $b-a\ge-2M$, so the left side is at least $a-2Md\ge g-2Md>0$. When interpreting $d$ as a mixture weight, also require $d\le1$; the algebraic statement itself does not need that additional restriction. The lemma is formalized over the real numbers.

**Lemma 3 (explicit budget).** For positive $M,K,g$, put $q=g/(4MK)$. Then $q>0$ and $2MKq=g/2<g$. This elementary identity is also formalized. The [extension note](../EXTENSIONS.md) applies this budget with $g=\gamma$ to preserve the finite obstruction under controlled contamination.

## 4. Formalization, checks, and limits

The Lean project defines labeled trees, the full pair-merger forest recursion, topology weights, MDC cost, and rooted NNI moves. Its finite theorem statements use these definitions directly. `Challenge.lean` copies those definitions verbatim and imports only Mathlib. `Solution.lean` restates the challenge theorems and proves them from `Main.lean`. The only deliberate proof placeholders are the challenge statements; implementation and solution files contain none. Neither Lean, Comparator, nor NanoDa has been run.

| Manuscript statement | Lean declaration / coverage |
|---|---|
| Theorem 1, finite recurrence model | `five_taxon_trap`, `reference_cost`, `rival_cost` |
| Exact margins in Theorem 1 | `quantitative_nni_margin`, `minimum_nni_margin_attained`, `nonlocal_improvement` |
| Normalization and nonnegative weights of the witness | `witness_normalized`, `witness_nonnegative` |
| Lemma 2 | `mixture_margin` |
| Lemma 3 | `padding_error_identity`, `padding_error_budget` |
| Interpretation of the finite kernel as the continuous-time MSC | Complete hand derivation in Section 2; not formalized |

The main manuscript advances the original question by ruling out a natural local characterization. [EXTENSIONS.md](../EXTENSIONS.md) separately gives explicit polynomial inequalities for an open obstruction region and a hand proof of an infinite family; these are outside the claimed Lean scope. It does not classify all branch-length regions, determine the complete set of asymptotic MDC optima, establish a polynomial-time general algorithm, or resolve the original question. A useful next formalization step is the block-substitution theorem for arbitrary distinctly labeled trees; a useful mathematical next step is to determine whether a bounded-size class of multicluster changes can detect every MDC anomaly. No positive assertion about such a bound is made here.

## References

1. C. V. Than and N. A. Rosenberg (2011). *Consistency Properties of Species Tree Inference by Minimizing Deep Coalescences*. Journal of Computational Biology 18(1), 1–15. https://doi.org/10.1089/cmb.2010.0102. Author PDF: https://rosenberglab.stanford.edu/papers/ThanRosenberg2011-JCB.pdf.
2. C. Than and L. Nakhleh (2009). *Species Tree Inference by Minimizing Deep Coalescences*. PLoS Computational Biology 5(9), e1000501. https://doi.org/10.1371/journal.pcbi.1000501.
3. C. V. Than and N. A. Rosenberg (2013). *Mathematical Properties of the Deep Coalescence Cost*. IEEE/ACM Transactions on Computational Biology and Bioinformatics 10(1), 61–72. https://doi.org/10.1109/TCBB.2012.133.

## Reproducibility and attribution

Run `python checks/verify.py` for the independent exact checks, and `python lean/scripts/sync_challenge_defs.py` for definition synchronization. The original problem is not marked solved. The-Anh Vu-Le directed the task; OpenAI Codex generated the construction, proof draft, code, and checks. No human endorsement or independent peer review is claimed.
