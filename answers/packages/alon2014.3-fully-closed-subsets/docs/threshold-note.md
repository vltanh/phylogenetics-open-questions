# A stronger threshold for locally closed random quartet systems

**Status: Claimed mathematical proof; Partial formalization.** This companion note is outside the main paper and the Palomar submission's formal claims. The deterministic criterion it invokes is covered by the main paper and Lean draft. The probability and asymptotic arguments below have not been formalized. No Lean compilation is claimed.

## Statement

For every fixed ε > 0, sufficiently large n admit a set Q of Θε(n log n) resolved quartets on all n taxa such that:

1. Every tree displays at most a (1/3 + ε) fraction of Q.
2. Every subset of at most cε n/√log n quartets is compatible and fully closed.
3. For each such subset, every quartet topology on every absent support occurs in a completion.
4. Starting from Q, arbitrary sound inference rules using at most that many premises make no progress, even when iterated adaptively.

Here cε is a positive constant. All logarithms are natural. This strengthens the n/log n scale of Alon–Snir–Yuster's construction in the direction asked by catalogue question alon2014.3. No optimality claim is made.

## Deterministic input

The main paper proves: if every subfamily S with 2 ≤ |S| ≤ k covers at least |S| + 4 taxa, every subfamily of size at most k is compatible and fully closed. The proof uses Grünewald's published slim-compatibility theorem, with that theorem exposed as an explicit hypothesis in the Lean draft. All three missing-support resolutions occur in completions.

The exact deterministic obstruction is a subfamily with 2 ≤ |S| ≤ k and |L(S)| ≤ |S| + 3. The Lean targets local_slack_iff_no_bad and local_slack_closed encode precisely this equivalence and implication.

## Finite probability bound

Let A₁,…,Aₘ be independent uniformly chosen four-subsets of an n-set. Treat the sample as indexed, allowing repetitions. For 2 ≤ s ≤ k and k + 3 ≤ n, let Eₛ be the event that some s indices have union of size at most s + 3. Every such union is contained in an (s + 3)-set. Therefore

\[
 \Pr(E_s)\le {m\choose s}{n\choose s+3}
       \left(\frac{{s+3\choose4}}{{n\choose4}}\right)^s. \tag{1}
\]

The binomial ratio is at most ((s + 3)/n)⁴ because each of its four factors (s + 3 − i)/(n − i) is at most (s + 3)/n. Combining this with the usual bound C(a,b) ≤ (ea/b)ᵇ yields

\[
 \Pr(E_s)\le \frac{e^3n^3}{(s+3)^3}
 \left[\frac{e^2m}{s}\left(\frac{s+3}{n}\right)^3\right]^s. \tag{2}
\]

Set D = 125e²/8 and λ = Dm/n³. For s ≥ 2, we have s + 3 ≤ (5/2)s. Hence the bracket in (2) is at most λs². Choose

\[
 k=\left\lfloor\sqrt{\frac{n^3}{4Dm}}\right\rfloor. \tag{3}
\]

Then λs² ≤ 1/4 for s ≤ k. When m = Θ(n log n), k = Θ(n/√log n), and k + 3 ≤ n eventually.

## The sum tends to zero

Let L = ⌈4 log n⌉ and b = λL². For m = Θ(n log n),

\[
 b=O(\log^3n/n^2).
\]

For sufficiently large n, b < 1. Summing (2), with its prefactor bounded by e³n³, gives

\[
 \sum_{s=2}^{\min(k,L)}\Pr(E_s)
 \le e^3n^3\sum_{s=2}^{L}b^s
 \le \frac{e^3n^3b^2}{1-b}
 =O(\log^6n/n)=o(1). \tag{4}
\]

For the larger s, the bracket is at most 1/4, so

\[
 \sum_{L<s\le k}\Pr(E_s)
 \le e^3n^3\sum_{s>L}4^{-s}
 \le \frac{4e^3}{3}n^3\,4^{-L}
 =O(n^{3-4\log4})=o(1). \tag{5}
\]

The exponent 3 − 4 log 4 is negative. Equations (4)–(5) show that no local support obstruction occurs with probability 1 − o(1).

## Intersecting with the global incompatibility event

It suffices to consider 0 < ε < 2/3. Independently assign one of the three resolutions to each support, uniformly, and let

\[
 m=\left\lceil4\varepsilon^{-2}n\log n\right\rceil.
\]

Alon–Snir–Yuster, Lemma 3.3, prove that with probability at least 2/3 no tree satisfies more than a (1/3 + ε) fraction of these independently sampled quartets. Their lemma applies to sampling with replacement.

With probability 1 − o(1), the support condition above also holds up to k from (3). Because k ≥ 2 eventually, this event excludes repeated supports: two equal supports have union of size four, witnessing E₂. Thus the sample is a set of exactly m quartets.

If all n taxa must occur in the supports, the probability of a missing taxon is at most

\[
 n(1-4/n)^m \le n\exp(-4m/n)=o(1).
\]

Intersecting the global-score event with these two events has positive probability for sufficiently large n. The deterministic theorem gives compatibility, full closure, all three missing-support completions, and the bounded-rule consequence. Equation (3) gives the claimed order. For ε ≥ 2/3 use any smaller positive parameter.

## Verification and remaining work

The finite union bound (1) was checked by exact enumeration of all indexed samples for four small parameter triples, including (n,m,k) = (7,3,3), where the true obstruction probability is 139/175 and the sum of union bounds is 90/49. Bounds above one are valid union bounds and were not interpreted as probabilities.

The proof above and its constants were independently reviewed by a second agent. This is not a human review or a kernel check. The present formalization covers the exact deterministic obstruction and its semantic consequence, with the published slim theorem as a parameter. Formalizing (1)–(5), the independent sampling space, and the cited score bound remains work for a later submission. No result of this note is included in the fourteen compared Palomar targets.

## Primary sources

- N. Alon, S. Snir, and R. Yuster, *On the compatibility of quartet trees*, SIAM Journal on Discrete Mathematics 28 (2014), 1493–1507. [DOI](https://doi.org/10.1137/130941043); [author-hosted final PDF](https://math.haifa.ac.il/raphy/papers/sub-compat.pdf). The global bound is Lemma 3.3.
- S. Grünewald, *Slim sets of binary trees*, Journal of Combinatorial Theory, Series A 119 (2012), 323–330. [DOI](https://doi.org/10.1016/j.jcta.2011.09.007); [arXiv](https://arxiv.org/abs/1006.5280). The deterministic compatibility input is Theorem 1.1.
- Y. Luo, *Phylogenetic Constraint Satisfaction Problems: Satisfiability, Approximation, and Local-Global Tradeoffs*, M.S. thesis, UC Santa Cruz, 2024. [Primary repository](https://escholarship.org/uc/item/5k55d846). Theorem 4.1.1 gives the general n/(log n)^(2/(r−2)) local satisfiability scale, which is n/log n for quartets. It does not state full closure or the n/√log n bound above.
