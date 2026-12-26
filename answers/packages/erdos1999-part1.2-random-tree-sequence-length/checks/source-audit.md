# Source and prior work

| Source | Exact scope |
| --- | --- |
| [Erdős, Steel, Székely and Warnow, Part I](https://users.renyi.hu/~elp/Short/ErdosSSW-RSA99.pdf), §§6.2–6.3, pp. 176–181, Eq. (44) and closing paragraph | Uses corrected Neyman two-state distances for both algorithms. Defines the uniform distribution on labelled topologies and the rooted leaf-splitting Yule–Harding distribution, later suppressing its root. Asks about actual performance beyond sufficient conditions. |
| [Part II](https://doi.org/10.1016/S0304-3975(99)00028-6), Lemma 1, Eq. (1), §6.3, Eq. (37), Theorem 13 and Table 1, §8 Corollary 1 | Gives the path parity law, correction, sufficient lengths for the two methods and coarse random-topology diameter estimates. Theorem 13(ii)'s proof bounds the unrooted diameter between the rooted height and twice that height. |
| [Agarwala et al.](https://doi.org/10.1137/S0097539795296334), Definition 2.1, Lemmas 3.4–3.5 and Theorem 3.6 | Guarantees a factor-three approximation. The accuracy event gives a strict metric. |
| [Lacey and Chang](https://doi.org/10.1016/j.mbs.2005.11.003), §§2.3 and 3–4, Theorem 1 | Studies NJ with corrected JC distances on deterministic caterpillars. Those examples do not control convergence integrated over the two topology laws here. |
| [Le Gall](https://doi.org/10.1214/154957805100000140), Theorem 1.15 and pp. 267, 269 | The contour scaling also applies to uniform full binary plane shapes conditioned on odd vertex count. The variance is one. |
| [Wang](https://doi.org/10.1214/ECP.v20-4193), Eq. (2), Remark 1 and Theorem 1 | The Brownian-tree diameter has a density. The excursion in Remark 1 equals the standard excursion times $\sqrt{2}$ in law. |
| [Mallein](https://arxiv.org/pdf/1605.08292), Theorem 1.1 and Lemmas 2.4, 3.1 and 4.2 | Centered maximum, many-to-one identity, random walk estimate and curved barrier. The time-one offspring law satisfies (1.1) to (1.3). No continuity assumption on the increments enters the estimates. |
| [Devroye](https://doi.org/10.1145/5925.5930), §§1–2 | Identifies the homogeneous height constant, which agrees with the minimization for constant increments in this draft. |

The [safety radius](https://doi.org/10.1007/PL00008277) for neighbor joining is applied in the same units as the data. A uniform factor of two converts Part II's distance to $-\log r$. A pair with $r>0$ can have a nonpositive empirical correlation. This event blocks the full matrix independently of either algorithm's tie rule.

For the weighted Yule process the reflected walk in Mallein's Lemma 3.1 has curve $-f$ and shift $y>0$. Use the endpoint interval $[r,r+1]$ below the barrier. The many-to-one weight contributes at most $(l+1)^{3/2}\exp(r+1-y)$ at generation $l$. The random walk factor of order $l^{-3/2}$ cancels this power. Tightness follows by summing the resulting estimates with weights $\exp(2(y-r))$ before removing the barrier. At the leaf-count stopping time the comparison uses the uncentered sum, which is monotone.

The numerical examples in [verify.py](verify.py) test the geometry and the probability identities. They do not estimate the asymptotic laws.
