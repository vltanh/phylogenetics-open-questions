# How often does an inconsistent quartet system fail a quintet test?

[Research paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Independent checker](verify.py)

Catalogue question lin2026-strong.3 asks how the probability of a bad five-taxon restriction bounds the normalized quartet distance from the nearest binary phylogenetic tree. The input specifies one resolved topology for every four-set. Lin poses the question in Section 7 of the 23 November 2026 revision. [Source paper](https://arxiv.org/html/2608.00987v2#S7)

For distance $d>0$ and bad-quintet density $b$, set $k=\min(n,148\lceil\log(6)/d\rceil)$. We prove

$$
\frac{10}{3\binom{k}{4}}\le b\le \min(1,5d), \qquad b\ge 80(d/444)^4.
$$

The factor 5 is sharp on every $n\ge5$. A complete system on $3t$ taxa has exactly $9\binom{t}{3}$ bad quintets and requires exactly that many quartet changes. Along this family $b/d^2\to15/4$. The optimal exponent of a uniform power-law lower bound remains between 2 and 4.

## Proof and verification

An inconsistent $k$-set has at least $k-4$ bad quintets. The six-taxon propagation proof and double counting turn a sampled-set rejection guarantee into a uniform-quintet bound. The exact upper bound and cyclic construction have proofs over explicit ternary quartet systems. The nearest-tree lower bound quantifies over every locally compatible assignment, using the five-taxon characterization of full tree-induced systems.

| Source | Formal statement |
| --- | --- |
| [QuintetWords.lean](QuintetWords.lean), [SixRecognition.lean](SixRecognition.lean) | All fifteen words from the 120 five-tip caterpillar orders and compatibility of a sixth restriction given its five compatible overlapping restrictions. |
| [QuintetDensity.lean](QuintetDensity.lean) | At least $k-4$ witnesses per inconsistent $k$-set, and $5p_k\le\binom{k}{4}b$ for the uniform $k$-set rejection probability $p_k$. |
| [QuartetApplication.lean](QuartetApplication.lean) | `actual_propagation`, `quartet_upper`, `quartet_lower` and `universal_minimum_bad` specialize the finite counts to full quartet systems. |
| [SharpUpper.lean](SharpUpper.lean) | `oneEdit_sharp` gives $D=1$ and $B=n-4$ for any prescribed four-set whose ordered-caterpillar entry is changed. |
| [CyclicBlocks.lean](CyclicBlocks.lean) | `cyclic_family` constructs all $3t$-taxon instances, exhibits the closest ordered caterpillar, lower-bounds all other compatible comparators and counts the bad quintets. |
| [DensityRates.lean](DensityRates.lean) | `quartic_soundness` gives the explicit fourth-power estimate under the sampled-set premise. `family_fractions`, `scaled_distance_limit`, `scaled_bad_limit` and `quadratic_limit` give exact densities and their limits. |

The external probabilistic input for `quartet_lower` and `quartic_soundness` is written as the hypothesis $p_k\ge2/3$. The paper derives it from Lin's adaptive tester theorem and the exchangeability of its initial taxon samples. The published equivalence of global tree realizability with quintet consistency identifies the formal comparator with binary phylogenetic trees. The geometric probability of missing every bad quintet in independent draws and its query-complexity consequences are derived in the manuscript. [Lin, Theorem 2 and Section 3.2](https://arxiv.org/html/2608.00987v2#S3) · [Chang, Lin and Rossmanith](https://doi.org/10.1007/s00224-010-9276-5)

The package pins Lean and Mathlib v4.19.0. From this directory run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
python3 verify.py
```

The Python checker independently constructs the quintet code, checks all restrictions in the cyclic family for $t=2,\ldots,9$, and exhausts all 135,135 nine-taxon labeled trees to verify the predicted optimum of nine changes. It also checks one-edit equality on five through eight taxa.
