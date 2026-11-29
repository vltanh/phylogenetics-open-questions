# Sharp sampling laws for phylogenetic decisiveness under correlated taxon coverage

**Question.** Which hypotheses on correlated taxon losses give a sharp law for phylogenetic decisiveness? The draft *The last covered triple determines phylogenetic decisiveness* leaves this open. Two sufficient sampling models are persistent discovery and shared locus quality. In both, observed subtrees are exact restrictions of one unrooted binary tree. [Proof (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Original question](../discordance-and-collapse/independent-coverage/paper.pdf)

## Persistent discovery

Each species has an independent first-discovery time with distribution function $F$. Once discovered it belongs to every subsequent panel. For $n\ge4$, the first decisive panel is exactly the first one containing every species. Thus the probability of decisiveness by time $m$ is **$F(m)^n$**. If $n(1-F(m))\to\lambda$, success tends to $e^{-\lambda}$. If that expected number of undiscovered taxa diverges, success tends to zero. Independent discovery with a constant chance $p$ per step gives a threshold of $\log n/[-\log(1-p)]$ loci.

[NestedCoverage.lean](NestedCoverage.lean) proves the equivalence for the Steel–Sanderson four-way partition criterion, takes the product measure on actual taxon discovery times, and proves the finite probability and its critical window. For varying discovery probabilities $p_i$, it proves the limit $\exp(-e^{-t})$ when the integrated hazard $\sum_{i\le m}-\log(1-p_i)$ minus $\log n$ tends to $t$. The identification of the four-way criterion with uniqueness of tree restrictions uses the published [Steel–Sanderson theorem](https://doi.org/10.1016/j.aml.2009.08.009).

## Shared locus quality

Suppose each locus has a random quality $P_i\in[a,b]$, where $0<a\le b<1$. Given all qualities, the incidences are independent, with each taxon observed at locus $i$ with probability $P_i$. The quality sequence can have arbitrary dependence across loci.

Given the qualities, put $A_m=\sum_{i=1}^m-\log(1-P_i^3)$ and $K=\binom n3$. The probability that the first $m$ loci distinguish **all** trees on $n$ taxa is

$$
\exp\!\left(-K e^{-A_m}\right)+o(1).
$$

The error tends to zero uniformly over $m$ and every allowed sequence of qualities. In the window $A_m-\log K\to t$, the limit is $\exp(-e^{-t})$. The expected number of triples sampled at fewer than $r$ loci replaces $K e^{-A_m}$ if each pair of trees must be distinguished at least $r$ times, for any fixed $r\ge1$.

When the qualities vary randomly, the locus count can have a wider window. Suppose the quality takes two values $p_-<p_+$, initially equally likely, and stays in its current state at each step with probability $(1+\rho)/2$, where $0\le\rho<1$. Set $h_\pm=-\log(1-p_\pm^3)$ and $\mu=(h_-+h_+)/2$. The first decisive locus count is asymptotically normal after centering at $\log K/\mu$ and dividing by

$$
\frac{h_+-h_-}{2\mu^{3/2}}
\sqrt{\frac{1+\rho}{1-\rho}\log K}.
$$

Thus two sampling designs with the same stationary locus qualities and different persistence have the same leading threshold and different window widths.

## Verification

From this directory, run

```sh
lake exe cache get Mathlib.MeasureTheory.Constructions.Pi Mathlib.Analysis.SpecialFunctions.Complex.LogBounds Mathlib.Tactic.Ring Mathlib.Tactic.Positivity
lake build
python3 verify.py
```

[TripleDeficit.lean](TripleDeficit.lean) proves the finite recurrence for heterogeneous triple-hit probabilities in the standard library. The [Python checker](verify.py) computes the exact success probability for five taxa and four loci by summing over all 1,048,576 coverage matrices and independently over the 16 quality paths. For $p_-=1/3$, $p_+=2/3$ and $\rho=1/2$, both give $106307732365/446308403328$. It also verifies two triple-deficit means and the finite-length Markov variance formula through nine loci. The checker also enumerates all 243 nested-panel histories in a five-taxon model with three possible first-discovery times. The project uses Lean 4.37.0-rc1 and matching Mathlib. The shared-quality Poisson approximation and Gaussian limit are proved in the manuscript.

Build the PDF with two passes of `pdflatex paper.tex`.
