# Variance of the longest common subsequence of two fair binary words

## Original question

Chvátal and Sankoff define $v(a,b)$ on p. 306 as the maximum size of an ordered matching of equal letters and average over all $k^{2n}$ ordered pairs of words of length $n$. For $k=2$, this is the distribution of two words whose $2n$ bits are independent Bernoulli$(1/2)$ variables. Write $L_n=v(X,Y)$ for that random length. Section 5, p. 315 conjectures that $\operatorname{Var}(L_n)/n^{2/3}\to 0$. Table 6 on p. 314 reports finite-sample estimates for this model. [Chvátal and Sankoff (1975), model on p. 306](https://mathematicaster.org/teaching/lcs22/chvatal_lcs.pdf#page=2) · [Conjecture on p. 315](https://mathematicaster.org/teaching/lcs22/chvatal_lcs.pdf#page=11)

## Published bounds

- **Fair binary words.** Deslandes and Houdré prove $\operatorname{Var}(L_n)\le n/4$ for every $n\ge 1$ when all $2n$ letters are independent Bernoulli$(1/2)$. Their LCS definition uses the same strictly increasing pairs of equal-letter indices. Changing one bit changes the score by at most one, since deleting any match involving that bit leaves a common subsequence. This gives a first jackknife term $B_1(2n)\le 1/4$. Complementing both words simultaneously leaves the score unchanged, which forces the last term $B_{2n}(2n)=0$. The authors use convexity to bound $\operatorname{Var}(L_n)$ by $2n(B_1(2n)+B_{2n}(2n))/2\le n/4$. This halves the upper bound $n/2$ from Steele's Efron–Stein estimate. [Deslandes and Houdré (2026), §4.1 in the author manuscript, p. 20](https://arxiv.org/pdf/2401.03063v2#page=20) · [Published chapter](https://doi.org/10.1007/978-3-032-06057-0_5) · [Steele (1986)](https://doi.org/10.1214/aos/1176349952)
- **Strongly biased binary words.** Lember and Matzinger's Theorem 2.1 gives a constant $\varepsilon_0>0$ such that for each fixed $0<\varepsilon<\varepsilon_0$ there is $c(\varepsilon)>0$ with $\operatorname{Var}(L_n)\ge c(\varepsilon)n$ for all $n$. Here both words have i.i.d. Bernoulli$(\varepsilon)$ letters. The theorem rules out $o(n^{2/3})$ for sufficiently biased inputs. The fair probability $1/2$ lies outside the theorem's stated scope. [Lember and Matzinger (2009), §§1–2, Theorem 2.1](https://doi.org/10.1214/08-AOP436)

## Complement symmetry on the binary cube

Write the LCS length as a real function $f$ of independent uniform signs in $\{-1,1\}^{2n}$. In its expansion in the orthonormal characters $\prod_{i\in S} x_i$, the identity $f(-x)=f(x)$ forces every odd-degree coefficient to vanish. Parseval's identity gives $\operatorname{Var} f = \sum_{S\ne\varnothing}\widehat f(S)^2$.

For $x^{(i)}$ obtained by flipping sign $i$, the same orthonormality gives
$$
\sum_{i=1}^{2n}\mathbb E\bigl[(f(x)-f(x^{(i)}))^2\bigr]
=4\sum_{S\ne\varnothing}|S|\widehat f(S)^2.
$$
The right-hand side is at least $8\operatorname{Var} f$ because every nonempty set with a nonzero coefficient has size at least two. Each squared difference on the left is at most one, so $\operatorname{Var} f\leq n/4$.

The [formal proof](../chvatal1975.2-adjacent-swaps/lean/FairLCS/Main.lean) derives this bound in `published`. The [adjacent swap argument](../chvatal1975.2-adjacent-swaps/docs/paper.pdf) uses additional information about flips at consecutive positions to obtain $37n/160$ for $n\ge2$.

## Remaining problem

For the fair binary model, Deslandes and Houdré's Theorem 4.5 bounds the mean squared one-letter resampling effect away from zero. It gives a lower bound on $B_1(2n)$, the first term in their jackknife representation. Their Remark 4.6 explains why this is only a necessary condition for linear variance. Section 4.6 analyzes a further conditional route that assumes control of score changes in alignment blocks. These results leave the limit in the 1975 conjecture undetermined. [Deslandes and Houdré, §§4.5–4.6 and Remark 4.6](https://arxiv.org/pdf/2401.03063v2#page=25)
