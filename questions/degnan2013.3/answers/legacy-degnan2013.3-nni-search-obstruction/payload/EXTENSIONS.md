# MSC construction and the obstruction outside the anomaly zone

This companion contains hand proofs connecting the paper's finite certificate calculus to actual multispecies-coalescent (MSC) gene trees. The finite algebra, set incompatibility, split-replacement bound, convolution, and union bound have complete source-reviewed Lean drafts. The continuous-time processes and unrooted graph representation below are not yet encoded in Lean. Neither Lean nor Palomar Comparator has been run.

## 1. A permanently missing split

In a rooted gene tree a merger creates a clade that remains a clade regardless of all later mergers. Orient an unrooted tree's nontrivial splits toward the side that does not contain a fixed outside outgroup. Those sides form a compatible (laminar) family: two are nested or disjoint. A rooted merger clade that excludes the outgroup is one of these sides whenever it and its complement both have at least two leaves.

Consider a species clade `((a,b),(c,d))`, with the outside outgroup elsewhere in the tree. Its two cherry splits are markers. A first merger of one of `ac, ad, bc, bd` creates a clade incompatible with both markers. If the first merger is `ab` and the next joins it to `c` or `d`, the resulting three-leaf clade is incompatible with the `cd` marker. The two symmetric cases destroy `ab`. The outside outgroup is essential for the three-leaf clade's complementary side to be nontrivial, even when there is only one block.

An NNI around an internal edge replaces its split and keeps all other splits. This follows by writing the four incident subtrees as A,B,C,D: the split AB|CD is replaced by AC|BD or AD|BC, while each internal split within a subtree and each subtree attachment split is unchanged. Hence an NNI path needs at least as many steps as there are distinct species splits absent from the gene tree. The paper's `marker_path_bound` proves this implication for the resulting one-replacement set path.

## 2. Exact independent marker law

Let each child-cherry population have length t, with x=exp(−t). Observe the first h units of the exclusive population immediately ancestral to the four-taxon clade, and write y=exp(−3h). Only count markers on the event that both child cherries failed to merge; this has probability x². All other outcomes receive marker score zero, whether or not additional marker loss occurs.

Given four separate lineages, the total first-event rate is 6. Each of the four cross-pairs has rate 1. Thus the probability of a specified first pair before time h is

`(1 − exp(−6h))/6 = (1−y²)/6`.

For a specified first pair followed by a specified second pair, with any subsequent events allowed, the integral is

`∫₀ʰ exp(−6s) [1−exp(−3(h−s))]/3 ds = (1−y)²/18`.

There are four first-cross witnesses, giving score 2, and four disjoint correct-first/cross-second witnesses, giving score 1. Therefore

`q₂=2x²(1−y²)/3`, `q₁=2x²(1−y)²/9`, `q₀=1−q₁−q₂`.

The score does not have to count every absent species split. It counts only these eight sufficient witnesses. This avoids any claim that its law is the full NNI-distance distribution.

Put m such clades on any rooted binary scaffold with one additional outgroup. Their observed population segments are disjoint, so standard independent coalescent clocks give independent block scores W₁,...,Wₘ within a locus. Each lost marker is a distinct species split. Hence, pathwise,

`d_NNI(G,S) ≥ W₁+...+Wₘ`.

The finite product law and lower-tail algorithm are exactly those in the paper. For multiple loci only the marginal law at each locus is required: no assumption of independence across loci is used by the union bound.

## 3. Fixed positive lengths and linear radius

Choose `x=999/1000`, `y=1/1000`; equivalently `t=log(1000/999)>0` and `h=log(10)>0`. The same values work at every m. For m=3r and n=12r+1, the paper proves

`P(any of L gene trees is within NNI distance 4r of S) ≤ min(1,L βʳ)`,

where `β=475767400508642888542421866752173567 / 500000000000000000000000000000000000 < 1`.

Thus for any polynomial number of loci, with probability tending to one, every observed gene tree lies outside a radius approximately n/3 around the species tree. A method that searches only the union of those NNI balls can exclude the true species tree. This is a worst-case obstruction, not a claim that such failure is typical under a specified species-tree prior.

## 4. The species tree can still be the unique mode

This strengthens the obstruction in the direction of anomaly-aware search: the failure persists when the matching unrooted topology is uniquely most probable.

First consider an isolated balanced four-leaf clade with child lengths t and an infinitely long stem. Its matching rooted gene topology has probability

`p = (1−2x/3)²`.

The two discordant balanced topologies have probability `x²/9`. The four caterpillars containing one of the two original cherry pairs have probability `x/3−5x²/18`. The remaining eight caterpillars have probability `x²/18`. These values follow by conditioning on whether zero, one, or both child cherries coalesce before their populations join. They sum to one.

For `6/7≤x<1`, the largest rival probability is `q=x²/9`, and the strict local gap is

`γ=p−q=(1−x)(1−x/3)>0`.

In an ideal experiment, let all m four-leaf clades finish coalescing independently before a deterministic binary scaffold joins their single surviving lineages. The matching full topology has probability p^m. Any other supported topology differs in at least one local rooted block, so its probability is at most q p^(m−1). The outside outgroup makes the map from rooted local choices and the fixed scaffold to full unrooted topologies injective. Unsupported topologies have probability zero. Thus the matching unrooted topology has gap at least

`gₘ=γ p^(m−1)>0`.

Realize this ideal model approximately with finite branch lengths. Give each exclusive four-leaf stem and each proper internal scaffold population length at least H. A block has at most three merger waiting times left, each with conditional rate at least one. By a union bound, failure to finish in time H has probability at most `3 exp(−H/3)`. Conditional on all lower clades having completed, each proper scaffold population has at most two lineages and fails to merge with probability at most exp(−H). There are at most m such populations. The union of these failures has probability at most

`3m exp(−H/3)+m exp(−H) ≤ 4m exp(−H/3)`.

Couple finite and ideal experiments by the same pair clocks in each completed population. Off that union, they produce the same unrooted topology. The finite distribution is therefore within that failure probability in total variation of the ideal distribution.

Choose `Hₘ=3 log(16m/gₘ)`. Then this error is at most gₘ/4. Each topology probability changes by at most gₘ/4, so the matching topology retains gap at least gₘ/2 over every rival; the final margin step is `mode_persists` in Lean. For the explicit x above, Hₘ≥h. Observe only the first h units of each long exclusive stem: the marker law in Section 2 is unchanged.

The species tree can be made contemporaneous and ultrametric. Assign internal node times respecting these minimum branch lengths and the prescribed local cherry length t, lengthening stems or scaffold populations when needed. Give each sampled tip the necessary positive pendant duration to a common present. With one sampled copy per tip, extending pendant populations does not change any merger distribution. All internal lengths remain finite and positive.

## 5. What remains open

This work gives a computable, one-sided lower-tail certificate and a family that rules out universal nearby-gene search guarantees. It does not determine the full NNI-distance distribution in Degnan's question. It does not give average-case behavior under a species-tree prior, or optimal constants in the linear-radius obstruction. A precise analysis under Yule-generated branch lengths is a natural next target.

The mathematical proof above has been independently reviewed by a parallel agent and checked on exact finite instances. Formalizing the MSC sample-path coupling, outgroup-oriented split representation, and NNI graph operation is still required before the complete biological application can be called kernel verified.

## Sources and avoided inference

- J. H. Degnan (2013), *Anomalous Unrooted Gene Trees*, DOI [10.1093/sysbio/syt023](https://doi.org/10.1093/sysbio/syt023), original question and anomaly context.
- C. V. Than and N. A. Rosenberg (2013), *Mathematical Properties of the Deep Coalescence Cost*, DOI [10.1109/TCBB.2012.133](https://doi.org/10.1109/TCBB.2012.133), [author manuscript](https://rosenberglab.stanford.edu/papers/ThanRosenberg2013-TCBB.pdf). Their analysis does not give a universal ordering between the two distances. The present proof uses missing splits directly and does not assume an NNI/deep-coalescence inequality.

The proposed new contribution is the persistent-marker construction, its exact practical tail certificate, and the simultaneous finite-positive, uniquely modal realization. The literature check was targeted, not an exhaustive priority certification.
