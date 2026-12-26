# Selection, attribution and remaining work

## Selection

The initial priority was the 2000 parent-consensus questions `steel2000-supertrees.2` and `.4`. The audit found substantial prior machinery: rooted strict consensus was already polynomial, counting consistent binary parents is #P-complete (Bordewich–Semple–Talbot 2004), exponentially many binary parents were already exhibited by Böcker (2002), and SIESTA (Vachaspati–Warnow 2018) already computes compact optimal-tree sets, counts, split frequencies and consensus. A generic subset recurrence was therefore parked.

The Gent (2003) ultrametric encoding route was also parked after locating Moore–Prosser's direct 2008 follow-up. No new claim is made on those questions.

The next target was the weighted q-MAXRTC question `.3`. Reading the 2010 Byrka–Gawrychowski–Huber–Kelk source revealed its explicit weighted framework. The target was redirected to **`jansson2023.1`**, the still-open approximation-ratio question. The weighted implementation is retained as an application of credited machinery. Only `.1` should be indexed as the primary question of this directory.

The prior repository screening excluded Wilkinson triplet/quartet and MSS work (PRs 19, 34, 81), the Jansson 2012 MinRS/MinIS work (PRs 10, 86, 93), the compatible-input q-MAXRTC hardness package (PR 37), and the RF–MRP/SDM calibration work (PR 48). The ratio improvement is different from the compatible-input hardness question `.2`.

## Sources inspected

1. Jansson, Mampentzidis and Sandhya, *Building a small and informative phylogenetic supertree*, Information and Computation 294 (2023), 105082. Full author-hosted PDF: https://www.df.lth.se/~jj/Publications/q-resolved_MAXRTC10_Inform_Comput_2023.pdf . Definitions, Lemma 3.1, Section 3.2 and Table 1 were inspected. The even bound in Theorem 3.3 discards one available internal node before refinement.
2. Byrka, Gawrychowski, Huber and Kelk, *Worst-case optimal approximation algorithms for maximizing triplet consistency within phylogenetic networks*, JDA 8 (2010), 65–75. https://doi.org/10.1016/j.jda.2009.01.004 . The primary abstract and author preprint explicitly cover weights. Conditional expectations and weighted applicability are credited.
3. Vachaspati and Warnow, *SIESTA*, BMC Genomics 19 (2018), 252. https://doi.org/10.1186/s12864-018-4621-1 . Full primary article inspected for the parked consensus route.
4. Bordewich, Semple and Talbot, *Counting consistent phylogenetic trees is #P-complete* (2004). Full author PDF: https://www.math.canterbury.ac.nz/~c.semple/papers/BST04.pdf . Counting hardness is prior work.
5. Moore and Prosser, *The Ultrametric Constraint and its Application to Phylogenetics*, JAIR 32 (2008), 901–938. https://arxiv.org/abs/1401.3438 . The abstract and source listing identify direct follow-up to Gent (2003).

A bounded search on 2026-11-29 did not locate the improved even-q allocation. This is not an exhaustive novelty or publication-priority certification.

## Established result

For every even q=2h+2, use h normal star attachments with mass sqrt(5)/D and a special two-level attachment with masses 1/D and 2/D, where D=h sqrt(5)+3. The template has q internal vertices before empty groups are removed. Its per-triplet probability is `(1−5/D²)/3`, strictly greater than the published even-q guarantee for q≥4. Weighted conditional expectations give a deterministic assignment. Normalization and refinement return exactly q internal vertices without reducing a nonnegative score. All definitions and boundary cases are explicit.

## Parked strengthening: possible sharp absolute ratio

This argument is **not part of the claimed/formal result**. It has not received the complete structural/Lean audit and must not be indexed as a solution of `.1`.

For a root with child-subtree masses x_i and optimal unresolved densities h_i in (0,1], the resolved orientation mass has the separable form

`F(x)=sum_i [x_i²−((2+h_i)/3)x_i³]`, with sum x_i≤1.

At a simplex maximum, three positive child masses appear impossible. Symmetric ± perturbations of a pair force `a_i*x_i+a_j*x_j≥2/3`, where `a_i=(2+h_i)/3≤1`. Summing three pair inequalities forces exactly three equal masses 1/3 and all a_i=1; the cubic direction `(t,t,−2t)` then strictly improves the objective. Two active children force zero root mass because at least one has x_i≤1/2 and can be increased under slack.

For a binary root the reciprocal square-root capacity is additive. A unary root transforms capacity c to `(2c²+1)/sqrt(4c²+1)`, whose increment appears decreasing for c≥1. This suggests optimal capacities `(q+1)/2` for odd q and `q/2−1+3/sqrt(5)` for even q. Completing this requires a fully audited finite-tree induction, pruning/zero-mass treatment, and the finite-n asymptotic upper bound from the full triplet set. The current paper asserts only the explicit lower guarantee.

## Remaining questions

- Optimal relative approximation ratios for every fixed q≥3.
- A completed universal optimality proof for the absolute guarantee.
- A performance evaluation against published implementations on biological data; none is claimed here.
- Lean elaboration/kernel replay and independent human mathematical review.
