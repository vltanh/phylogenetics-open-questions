# Variance of a longest common subsequence of fair binary words

`chvatal1975.2` · [Chvátal and Sankoff, p. 315](https://doi.org/10.2307/3212444) · [Catalogue question](../../../questions/chvatal1975.2.json)

For independent uniform binary words of length $n$, let $L_n$ be the length of a longest common subsequence. Does $\operatorname{Var}(L_n)/n^{2/3}$ tend to zero?

## From flips to swaps

Complementing both words preserves every match. This symmetry gives the [published bound](../../../answers/packages/chvatal1975.2-binary-lcs-variance/README.md) of $n/4$. A linear lower bound for sufficiently biased letters does not apply to fair letters.

The [draft](../../../answers/packages/chvatal1975.2-adjacent-swaps/docs/paper.pdf) proves $\operatorname{Var}(L_n)\le37n/160$ for $n\ge2$. Swapping neighboring letters can cost at most one match. This restricts the quadratic Fourier coefficients when few single-bit flips leave the score unchanged. A moment estimate gives a uniform saving in the coefficient of $n$. The growth exponent remains open.

[Formal proof and exact checks](../../../answers/packages/chvatal1975.2-adjacent-swaps/README.md) · [Scope](../../../relationships/chvatal1975.2--answer--chvatal1975.2-adjacent-swaps.json)
