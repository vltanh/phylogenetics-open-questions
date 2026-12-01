---
title: "Probability weighting for PSAR's distinct alignment ensembles"
author: "Research draft prepared for The-Anh Vu-Le"
date: "29 November 2026 — Partial"
fontsize: 10pt
geometry: margin=0.9in
---

## Abstract

PSAR proposes weighting its alternative alignments by their probabilities. Its published method and released implementation retain only distinct sampled alignments, pool different leave-one-sequence-out contexts, and then average the resulting files. These operations make the sampling design essential: a posterior probability alone is not the appropriate finite-sample weight. We give the exact inclusion correction for arbitrary finite designs, characterize all fixed linear weights that are unbiased for every alignment feature, and specialize the correction to independent, nonidentical draws. This is an application of established Horvitz–Thompson theory, not a new general sampling theorem. We also prove a sharp small-budget obstruction: two Bernoulli draws admit an unbiased distinct-support mean, but after any number of draws at least three, no distribution-independent rule on the observed support can remain unbiased for every Bernoulli parameter. A separate conditioning identity exposes dilution from contexts that cannot change a residue pair. An exact-rational implementation accepts explicit proposal laws and target masses. The package is a **partial answer** to `psar.4`: it settles how to weight a declared finite ensemble, while leaving HMM integration and empirical biological accuracy open. All fifteen numbered mathematical claims have matching, source-reviewed Lean proof drafts; the drafts have not been compiled.

## 1. The question and the released computation

Kim and Ma [1, Discussion] propose improving PSAR's pair score by giving alternative alignments unequal contributions according to their probabilities. The method first removes one sequence, preserves the other rows as a profile, and resamples an alignment of that sequence against the profile. Crucially, the Methods section explicitly says that only distinct sampled alignments are collected.

The authors' released code [2], commit `5e6967775bb7f2ec2c2de8dd497d2b96dcb7a77e`, confirms this interpretation. In `psar.cpp`, a map keyed by the complete alignment string stores each alignment once; every context starts from the original input alignment. Gapless target rows are skipped, and the number of draws for an active row is its gap size. The stored value is the exponentiated score returned by the originating model. In `scores.cpp`, each observed residue-pair occurrence is counted once per distinct file and the count is divided by the number of files. The stored model score is not read by the scoring step. We assume a fresh output directory when relating the source to its intended sample set.

The mathematical target must therefore be declared. This note does not identify a probability under one context with a probability under the pooled ensemble, nor does it identify either with biological correctness. It also does not assume that the C++ traceback implementation, its floating-point arithmetic, random generator, or threshold option realizes a proposed ideal HMM law exactly. The finite laws below must be the actual laws of the declared design.

The weighting principle is already available in Horvitz–Thompson [3]. Our contribution is its precise application to PSAR's distinct and overlapping ensembles, the limits of support-only repair, and a transparent reference scorer. PSAR-Align [4] supplies important subsequent work on posterior-supported realignment; it does not remove the need to specify the distinct-sample design considered here. The literature and repository audit is recorded separately.

## 2. What a distinct-ensemble weight must satisfy

Let $\Omega$ be a finite set of alignment identities. Let $T$ be a finite sample-outcome space with probability mass $R(t)$ and let $I_x(t)\in\{0,1\}$ indicate whether alignment $x$ occurs at least once in outcome $t$. Define its inclusion probability

$$\pi_x=\sum_{t\in T}R(t)I_x(t).$$

Let $p_x$ be a declared target probability law on $\Omega$. For a residue pair, $h(x)$ is one if the pair is aligned in $x$ and zero otherwise. More generally the algebra applies to any real feature $h$. A fixed linear score on the distinct sample is

$$H_w(t,h)=\sum_{x\in\Omega}I_x(t)w_xh(x).$$

**Proposition 1 (expectation identity).**

$$\mathbb E H_w=\sum_x\pi_xw_xh(x).$$

*Proof.* Expand the expectation and interchange the two finite sums. The inner sum over sample outcomes is $\pi_x$. This requires no independence assumption. $\square$

**Theorem 2 (complete fixed-weight characterization).** The equality

$$\mathbb E H_w(t,h)=\sum_xp_xh(x)$$

holds for every real feature $h$ if and only if $\pi_xw_x=p_x$ for every $x$.

*Proof.* Necessity follows by taking $h$ to be the indicator of each singleton $\{x\}$. Sufficiency follows from Proposition 1. In particular, every positive-inclusion state's weight is forced to be $p_x/\pi_x$. $\square$

**Corollary 3 (design-aware correction).** If $\pi_x=0$ implies $p_x=0$, then

$$\widehat\mu(h)=\sum_{x:\,I_x=1}\frac{p_xh(x)}{\pi_x}$$

is unbiased for $\mu(h)=\sum_xp_xh(x)$. Terms with $p_x=\pi_x=0$ are defined as zero.

*Proof.* At positive inclusion mass, cancellation gives $\pi_x(p_x/\pi_x)h(x)=p_xh(x)$. Both sides are zero at the remaining states. Apply Proposition 1. $\square$

**Corollary 4 (support obstruction).** If $p_x\ne0$ but $\pi_x=0$ for some alignment $x$, no fixed finite weights can give an unbiased score for every feature.

*Proof.* The necessary equation in Theorem 2 would read $0=p_x$. $\square$

Thus, a sampling threshold that eliminates positive target mass cannot be repaired solely by weighting its retained outcomes. Either the proposal must cover that mass or the target must be explicitly restricted. Unbiasedness is a property of repeated sampling under the stated design; it is not a statement that a particular output lies near its target.

## 3. Computing inclusion probabilities for PSAR-style designs

Index individual draws by a finite set $D$. Draw $d$ has mass function $q_d$ on $\Omega$, independently of the other draws. An outcome is a vector $s:D\to\Omega$ with mass $\prod_dq_d(s_d)$, and $x$ is observed when some $s_d=x$.

**Lemma 5 (removing an atom).** If $\sum_yq_y=1$, then

$$\sum_{y\ne x}q_y=1-q_x.$$

*Proof.* Split the sum into its $x$ term and all other terms. $\square$

**Theorem 6 (independent-draw inclusion).** For the preceding design,

$$\pi_x=1-\prod_{d\in D}(1-q_d(x)).$$

*Proof.* The product mass normalizes to one by distributivity. The mass of outcomes with no occurrence of $x$ is

$$\sum_{s:\,s_d\ne x\ \forall d}\prod_dq_d(s_d)
 =\prod_d\sum_{y\ne x}q_d(y)
 =\prod_d(1-q_d(x)),$$

where the last step uses Lemma 5. Subtract this missing mass from one. This also covers the empty draw set. $\square$

For $k_i$ independent draws in context $i$, the same formula groups as

$$\pi_x=1-\prod_i(1-q_i(x))^{k_i}.$$

A natural declared target is a context mixture $p_x=\sum_i\alpha_iq_i(x)$, where $\alpha_i\ge0$ and $\sum_i\alpha_i=1$. The $\alpha_i$ need not be proportional to the sampling budgets. If the same alignment is reachable through several contexts, all contributions are required. The single probability retained from its first originating context is insufficient to specify this mixture or its inclusion probability.

`src/score.py` implements these formulas using exact rational arithmetic. Its inputs are complete finite proposal tables, nonnegative integer draw budgets, a target table or target-mixture weights, the observed alignment identities, and a pair indicator or bounded feature. The routine rejects positive target mass outside observable support. Complete finite tables are an explicit interface limitation: this implementation does not obtain them by exploring the full MSA space. For an integrated HMM implementation, evaluating an observed alignment's probability under every compatible context and computing each normalization remain additional work.

For example, with two proposals $(1/2,1/3,1/6)$ and $(1/4,1/4,1/2)$, budgets $(2,1)$, and target-mixture weights $(1/3,2/3)$, the inclusion probabilities are $(13/16,2/3,47/72)$. These are illustrative tables, not claimed outputs of PSAR's biological model.

## 4. Why familiar-looking corrections can fail

### 4.1 Losing multiplicities

Take three independent Bernoulli draws with success probability $p$. The nonempty observed support is either $\{0\}$, $\{1\}$, or $\{0,1\}$. A rule assigning values $a,b,c$ to these supports has expectation

$$F_p(a,b,c)=a(1-p)^3+bp^3+c\bigl(1-(1-p)^3-p^3\bigr).$$

**Proposition 7 (a concrete distinct-mean bias).** The uniform mean of the distinct observations uses $(a,b,c)=(0,1,1/2)$. At $p=1/3$ its expectation is $10/27$, different from $1/3$.

*Proof.* Substitute into the displayed polynomial. $\square$

**Theorem 8 (no distribution-independent repair for any budget $n\ge3$).** For every integer $n\ge3$, there are no real constants $a,b,c$ for which

$$a(1-p)^n+bp^n+c\bigl(1-(1-p)^n-p^n\bigr)=p$$

for every $p\in[0,1]$.

*Proof.* The cases $p=0,1$ force $a=0,b=1$. Since $(1/2)^n<1/2$, the case $p=1/2$ forces $c=1/2$. The resulting mean is $f_n(p)=(1+p^n-(1-p)^n)/2$. Direct expansion gives $f_2(p)=p$ and

$$f_{j+2}(p)-f_{j+1}(p)=\frac{p(1-p)}2\bigl((1-p)^j-p^j\bigr).$$

For $0<p<1/2$ and $j\ge1$, the right side is strictly positive. Induction therefore gives $f_n(1/3)>1/3$ for every $n\ge3$, contradicting the required equality. $\square$

This rules out every deterministic support-only rule, not only a linear estimator. Randomization independent of the data law also cannot help when its three support-conditional expectations are finite, because those expectations would supply the forbidden $a,b,c$. The latter sentence is an interpretation of Theorem 8; no extra probability formalism is claimed.

**Proposition 9 (two-draw boundary).** For two Bernoulli draws the distinct-support mean is unbiased:

$$p^2+\tfrac12\bigl(1-(1-p)^2-p^2\bigr)=p.$$

*Proof.* Expand the squares. $\square$

Corollary 3 does not contradict Theorem 8: its weights use the declared target and sampling law. Those inputs are precisely the information absent from a distribution-independent support-only rule. Keeping multiplicities and context labels is an alternative to discarding them and later correcting inclusion.

### 4.2 Double weighting and range

If draws already come from $p$ and each occurrence is additionally given weight $p_x$, the population numerator and denominator target $\sum_xp_x^2h(x)$ and $\sum_xp_x^2$. This is a different target; we make no finite-sample unbiasedness claim about their ratio.

**Proposition 10 (double-weighting example).** In a two-state model with pair-event mass $p=4/5$, the resulting population ratio is

$$\frac{p^2}{p^2+(1-p)^2}=\frac{16}{17}\ne\frac45.$$

*Proof.* Direct rational arithmetic. $\square$

**Proposition 11 (unbiasedness versus bounded scores).** Consider one draw with proposal masses $(1/4,3/4)$, target masses $(3/4,1/4)$, and the first-state indicator. The corrected score takes values $3$ and $0$, with expectation $3/4$. Dividing by the total observed correction weight instead gives values $1$ and $0$, with expectation $1/4$.

*Proof.* The first-state weight is $(3/4)/(1/4)=3$. Multiplying the two possible estimator values by their proposal probabilities gives the stated expectations. $\square$

Therefore, the unbiased output must not be presented as a confidence probability. The optional self-normalized output is bounded for nonnegative features and weights, but generally biased. The implementation reports both with these interpretations.

## 5. A separate issue: contexts that cannot change a pair

Realigning one row against an otherwise fixed profile preserves all residue pairs between unchanged rows. Consequently, for a declared mixture that retains draw multiplicities, only the two endpoint contexts can alter an original pair. If their mixture weights are $a,b$, their pair-retention probabilities are $r,s$, and all remaining contexts retain the pair, define

$$M=1-a-b+ar+bs,\qquad C=\frac{ar+bs}{a+b}.$$

Here $C$ conditions on selecting one of the pair's endpoints. This section concerns the declared multiplicity-preserving mixture. **It does not assert the same floor for the original deduplicated file average.** The elementary preservation observation is checked on literal alignment rows by the reference program; the Lean statements below formalize the displayed finite mixture, not the C++ row-realignment program.

**Proposition 12 (conditioning identity).** If $a+b\ne0$, then $M=1-(a+b)+(a+b)C$.

*Proof.* Substitute the definition of $C$ and cancel $a+b$. $\square$

**Proposition 13 (pooling bounds).** If $a,b\ge0$ and $r,s\in[0,1]$, then $1-a-b\le M\le1$. The lower bound is attained at $r=s=0$.

*Proof.* Each of $ar,bs$ is nonnegative and bounded above by $a,b$, respectively. $\square$

**Proposition 14 (conditional bounds).** Under the same assumptions, if $a+b>0$, then $0\le C\le1$.

*Proof.* The numerator lies between zero and $a+b$; divide by its positive denominator. $\square$

**Proposition 15 (large-context witness).** For 100 equally weighted contexts, if both endpoint contexts always break the pair, then $M=49/50$ while $C=0$.

*Proof.* Put $a=b=1/100$ and $r=s=0$. $\square$

The witness shows why correcting the sampling distribution and choosing an informative target are separate decisions. If neither endpoint is sampled, endpoint conditioning is undefined and should be reported as unavailable. These scores remain model-relative diagnostics.

## 6. Status, verification, and remaining work

The original question asks for an improved weighted PSAR score. This note provides an exact answer once the finite target and proposal design are specified, but does not establish improved detection of biological alignment errors. The result is therefore **Partial**. The general inclusion correction is known theory [3]; publication priority is not claimed for the finite-sum identities. The source-specific audit, support-loss obstruction, and distinction between pooling and endpoint conditioning are the items offered for review.

The Lean library and independent Palomar Challenge/Solution contain all fifteen numbered statements, with their paper proofs. The formalization uses finite real sums and product masses, not measure-theoretic probability. The code audit, Python refinement, HMM sampling law, and biological calibration are outside the formal theorem boundary. Exact independent enumeration checks 300 stratified designs, 900 inclusion identities, and 2,400 event-expectation identities. Additional checks cover duplicate invariance, uncovered targets, the two-draw boundary and arbitrary-budget drift, the range obstruction, and preservation of unchanged-row pairs.

Lean compilation, kernel verification, runtime axiom inspection, Comparator, and NanoDa have not been run. The package is prepared for submission validation, not asserted to have passed it. No external Palomar submission or independent human review is claimed. The concrete next step is an HMM adapter that exposes actual proposal probabilities and preserves context metadata, followed by biological benchmarking against the original distinct-file score.

## References

[1] J. Kim and J. Ma. PSAR: measuring multiple sequence alignment reliability by probabilistic sampling. *Nucleic Acids Research* 39 (2011), 6359–6368. DOI: [10.1093/nar/gkr334](https://doi.org/10.1093/nar/gkr334).

[2] J. Kim and J. Ma. PSAR source repository, commit `5e6967775bb7f2ec2c2de8dd497d2b96dcb7a77e`. [ma-compbio/PSAR](https://github.com/ma-compbio/PSAR/tree/5e6967775bb7f2ec2c2de8dd497d2b96dcb7a77e), especially `psar.cpp`, `scores.cpp`, and `model.cpp`. Accessed 29 November 2026.

[3] D. G. Horvitz and D. J. Thompson. A generalization of sampling without replacement from a finite universe. *Journal of the American Statistical Association* 47 (1952), 663–685. DOI: [10.1080/01621459.1952.10483446](https://doi.org/10.1080/01621459.1952.10483446).

[4] J. Kim and J. Ma. PSAR-Align: improving multiple sequence alignment using probabilistic sampling. *Bioinformatics* 30 (2014), 1010–1012. DOI: [10.1093/bioinformatics/btt636](https://doi.org/10.1093/bioinformatics/btt636).
