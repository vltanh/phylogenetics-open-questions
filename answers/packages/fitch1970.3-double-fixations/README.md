# Double fixations and covarion turnover in `fitch1970.3`

## The statistic in the original question

Fitch and Markowitz examine fixed replacements at two different nucleotide positions of a single codon on one internodal segment of their reconstructed cytochrome c tree. A second hit at the same nucleotide position can reduce the visible number of changes. Codon variability can also change between fixations on the segment. The authors ask for both effects to enter the calculation. [Fitch and Markowitz (1970), pp. 588–590, Table III](https://doi.org/10.1007/BF00486096)

Table III gives 32 estimated and 32 reconstructed doubles over 26 segments when the model uses 10 currently variable codons. It gives 5 expected and 10 found on the shorter segments ($2\le m\le 7$), and 27 expected and 22 found on the longer ones ($9\le m\le 30$). Agreement in the total can therefore coexist with a poor fit by segment length. The requested turnover is the loss of current variability after a fixation elsewhere. The authors mention interacting genes on p. 590. [Fitch and Markowitz (1970), Table III and its discussion](https://doi.org/10.1007/BF00486096)

## Published estimates of turnover

Fitch’s 1971 follow-up defines a codon as variable when a nondeleterious alternative amino acid can be reached by a single nucleotide replacement. For cytochrome c he reports an estimate of 4–10 currently variable codons and suggests that a variable codon’s probability of losing that status when another covarion fixes a mutation may exceed 0.75. These figures concern instantaneous variability under the fitted model and its persistence after substitutions. [Fitch (1971), Summary, p. 84](https://doi.org/10.1007/BF01659396)

Karon’s 1979 follow-up corrects Fitch’s derivations and estimation and treats genetic-code redundancy more fully. It also considers a variant in which the codon fixing the last minimum-mutation-distance-increasing substitution (MDI substitution) has the same probability of losing variability as the other variable codons. Karon reports an estimated average of at most five currently variable codons and loss of variability for roughly 35–65% of the covarions per MDI substitution. The turnover estimate is sensitive to changes in the data from the Fitch–Margoliash tree. Both the observation scale and the reconstructed tree matter when comparing these figures with Fitch’s. Fitch’s expanded 1976 cytochrome c analysis separately reports about 12 covarions for mammals. [Karon (1979), Summary, p. 197](https://doi.org/10.1007/BF01732339) · [Fitch (1976), Summary, p. 13](https://doi.org/10.1007/BF01738880)

## What can a turnover fraction imply?

For a fixed active size $c>1$, let $s$ be the probability of loss for the codon that just changed. Let $o$ be the average probability of loss among the other active codons. The expected fraction lost is

$$
\mu=\frac{s+(c-1)o}{c}.
$$

Averaging the loss indicators proves this identity without independent losses. Equal loss gives $\mu=o$. Protection of the changing codon gives $\mu=(1-1/c)o$. Solving for $s$ and imposing $0\le s,o\le1$ gives the exact interval for this mixture,

$$
\max(0,(c\mu-1)/(c-1))\le o\le\min(1,c\mu/(c-1)).
$$

A constant size is a model assumption. An upper bound on the fitted average size does not give a fixed $c$. Comparing the published percentages requires matching the event definitions as well.

If the conditional probability that a tracked codon loses variability at the next step given uninterrupted survival lies in $[l,h]$ at each step, survival through $r$ steps lies between $(1-h)^r$ and $(1-l)^r$ by multiplying the successive bounds. In particular a uniform conditional hazard between 0.35 and 0.65 would give survival between $0.35^r$ and $0.65^r$. An estimated average fraction lost per substitution does not by itself give these conditional bounds.

## A comparison with fixed site weights

For the static comparison associated with [Gillespie (1986)](https://doi.org/10.1093/genetics/113.4.1077), suppose the probabilities of endpoint differences at the first and second positions of codon $i$ are $x r_i$ and $y r_i$. Assume conditional independence given $i$, $\sum_i r_i=1$, nonnegative weights and positive marginal means. Averaging over $n$ codons gives marginal probabilities $x/n,y/n$ and joint probability $xy\sum_i r_i^2/n$. Their joint-to-product ratio is $n\sum_i r_i^2$, or $n/c$ for factors uniform on a support of size $c$. This measures concentration without a transition law for the active set.

[Lean calculations](../fitch1970.3-variable-triplets/lean/DoubleHits/Turnover.lean) cover the mixture, feasible interval, survival bounds and static ratio. The historical fit values come from the cited summaries. Those summaries do not give the full same-position correction or a calculation for each length in Table III. The [finite model](../fitch1970.3-variable-triplets/docs/paper.pdf) supplies an independent joint correction and treats the reported lengths as a separate observation problem.
