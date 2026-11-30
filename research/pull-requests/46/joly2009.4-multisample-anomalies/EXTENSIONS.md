# Complete threshold for arbitrary sampling counts (m,1,1)

This note supplies the continuous-time strengthening of the main manuscript.
It is a mathematical proof, not an additional claim of Lean verification. The
Lean project proves the displayed finite count identities, boundary positivity,
and positive-parameter existence for the explicit count expression. It does not
construct a stochastic process or formalize the entire argument below.

## Model and the exact reduction

The rooted species tree is `((A,B),C)`. Species A contributes `m >= 1` sampled
gene lineages, and B and C contribute one each. The terminal A population has
length `tau >= 0`; the internal AB population has length `t > 0`. Every unordered
lineage pair coalesces at rate one. Rooted gene trees are known exactly. The
criterion is ordinary, unnormalized rooted minimum-deep-coalescence (MDC).

Write `K_n(t)` for the number of lineages at time t in a Kingman process started
with n lineages. Let `H_j = sum_{i=1}^j 1/i`. At the top of A's terminal branch,
`L = K_m(tau)` lineages survive. Conditional on L=l, put n=l+1 and let
`K = K_n(t)` count the AB lineages reaching the root.

The three reduced expected costs, after the common terminal-species term is
removed, are

\[
 F_{AB}^{(n)}(t)=2\mathbb E H_{K+1}-3,
\]
\[
 F_{BC}^{(n)}(t)=1-\frac{2(\mathbb EK-1)}{3n(n-1)},
\]
\[
 F_{AC}^{(n)}(t)=F_{AB}^{(n)}(t)
                    +2(H_n-\mathbb E H_K).
\]

These formulas follow from actual tree costs, not a fitted probability table.
The cluster containing every leaf except C has as many maximal pure pieces as
the depth of C. A distinguished leaf in a Kingman tree with N lineages has
expected depth `2(H_N-1)`, because a merger at lineage count j includes its
current lineage with probability `2/j`. For the BC cluster, the cost is zero
exactly when B,C form a cherry, and one otherwise. Conditional on K=k, B is
still a singleton with probability `k(k-1)/(n(n-1))`; if so, its root cherry
probability with C is `2/(3k)`. Their product is `2(k-1)/(3n(n-1))`. At k=1
the singleton probability is zero, so the same product formula remains valid.
Finally, B and C have equal expected root depths, while B has acquired
`2(H_n-E H_K)` expected ancestral mergers inside AB. This proves the third
formula. Contracting each pure-A terminal subtree preserves all three internal
cluster costs; terminal costs are common to all candidate species topologies.

## The full classification

Set

\[
 \phi_n(k)=2H_{k+1}-4+\frac{2(k-1)}{3n(n-1)},\qquad
 D_n(t)=\mathbb E\phi_n(K_n(t)).
\]

For every n >= 2 and k >= 2,

\[
 \phi_n(k)-\phi_n(k-1)
   =\frac{2}{k+1}+\frac{2}{3n(n-1)}>0.
\]

The generator identity therefore gives, for finite t,

\[
 D_n'(t)=\sum_{k=2}^n p_{n,k}(t)\binom{k}{2}
                      [\phi_n(k-1)-\phi_n(k)]<0.
\]

Strictness holds because `p_{n,n}(t)=exp(-choose(n,2)t)>0` and n>=2. The finite
sum also proves continuity. As t tends to infinity, K_n(t) tends to one and
`D_n(t)` tends to `phi_n(1)=-1`. At t=0,

\[
 D_n(0)=2H_{n+1}-4+\frac{2}{3n}.
\]

This is zero for n=2 and strictly positive for every n>=3. Indeed the increment
from n to n+1 is `2/(n+2)-2/(3n(n+1))>0`.

For the original sampling scheme, the true-minus-BC contrast is

\[
 D_{m,\tau}(t)=\sum_{l=1}^{m}
                   p_{m,l}(\tau)D_{l+1}(t).
\]

This is a convex combination of strictly decreasing continuous functions, and
its limit is -1. If m>=2 and tau is finite, it has a strictly positive value at
t=0: the event of no coalescence in A has positive probability, and on that
event l=m>=2. Consequently there is a **unique** critical length
`t_*(m,tau)>0` such that

- `0 < t < t_*`: BC is the unique population MDC optimum; the true AB tree loses.
- `t = t_*`: AB and BC tie, and AC has strictly larger expected cost.
- `t > t_*`: AB is the unique optimum.

The exclusion of AC is strict for every t>0: in each component n>=2, there is
positive probability of a merger in AB, hence `H_n-E H_K>0`.

For m=1, `D_{1,tau}(t)=exp(-t)-1<0`, so the true AB tree is always uniquely
optimal. Thus adding samples can create an anomaly; no universal monotone
improvement statement is valid under unequal sampling.

## Exact evaluation and threshold bracketing

Let `lambda_j=choose(j,2)` and x=exp(-t). The transition probability is a sparse
polynomial

\[
 p_{n,k}(x)=\sum_{j=k}^{n}c_{n,k,j}x^{\lambda_j}.
\]

Start from `p_{1,1}=1`. For n>=2, set `p_{n,n}=x^lambda_n`. For k<n, the first
holding-time convolution gives

\[
 c_{n,k,j}=\frac{\lambda_n}{\lambda_n-\lambda_j}c_{n-1,k,j}
 \quad(j<n),\qquad
 c_{n,k,n}=-\sum_{j=k}^{n-1}c_{n,k,j}.
\]

All denominators are nonzero. The implementation `checks/anomaly.py` computes
the three scores using O(m^3) rational arithmetic operations and O(m^2) working
storage. This is an arithmetic-operation bound; it is not a uniform bit-cost
bound. Exact rational bisection in x yields a certified bracket for the unique
critical survival parameter. B bisection steps have width at most `2^-B` and
require O(B*m^3) rational arithmetic operations in the supplied implementation.

The local genealogy/count reduction above is the proof of the algorithm's
mathematical meaning. The independent checker separately enumerates labeled
gene trees and agrees on 36 parameter instances with m=1,2,3,4. The checker is
supporting evidence, not the proof for arbitrary m.

## Remaining scope

The original sampling question is not settled in full. Arbitrary sampling
vectors `(m_A,m_B,m_C)`, equal dense sampling of every species, larger species
trees, gene-tree estimation error, and the original authors' unrooted-input
search procedure are not classified here. These results concern the rooted MDC
criterion, not a most-frequent multi-labeled gene-tree definition of anomaly.
