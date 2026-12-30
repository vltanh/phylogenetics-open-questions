# Dominance and neutral drift of a quantitative character

Felsenstein asks how the heritability correction for short branches extends to multiallelic loci with dominance. Tachida and Cockerham give the relevant variance components. For a finite allele set with arbitrary symmetric diploid genotype values, the [paper](docs/paper.pdf) derives exact mean and variance formulas from independent gamete sampling. The population trait is the Hardy–Weinberg mean at the sampled frequencies.

For a sample of size $m=2N_e$, the mean increment is $D/m$ and the leading variance is $V_A/N_e$. The finite-size corrections involve the covariance of additive and homozygous dominance effects. The backward recurrence gives the expected tip mean after any fixed number of neutral generations. The mean increment vanishes at every frequency exactly when each genotype value is the midpoint of its homozygote values.

On independent one-generation branches with founder laws tending to $p$ and $q$, the difference of the increments scaled by $\sqrt m$ has Gaussian limit with variance $2(V_A(p)+V_A(q))$. This includes the point mass at zero. Changing additive variance can preclude a constant Brownian rate over long branches. Measurements on sampled offspring have additional sampling noise.

[Original question, p. 486](https://pmc.ncbi.nlm.nih.gov/articles/PMC1762641/) · [Tachida and Cockerham 1987](https://doi.org/10.1016/0040-5809(87)90057-8) · [Tachida and Cockerham 1989](https://doi.org/10.1093/genetics/121.4.839) · [LaTeX](docs/paper.tex) · [Contributions](docs/CREDITS.md)

## Verification

The [proof map](docs/FORMALIZATION.md) links the [moment calculations](lean/Drift/Main.lean) and the [projection error and characteristic functions](lean/Drift/Gaussian.lean) to the comparison targets. The manuscript uses the continuity theorem to interpret the characteristic functions as weak convergence. The [definitions](lean/Drift/Defs.lean) specify the ordered samples and the backward operator for ancestral pairs.

Run these commands in the package directory with the pinned Lean toolchain, Mathlib, Comparator, NanoDa and verified Con-Ron available.

```sh
python3 checks/verify.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 checks/comparator.py lean
sha256sum -c MANIFEST.sha256
sha256sum -c submission.sha256
```

The rational check enumerates count configurations. It compares the mean, variance and squared projection error with their formulas and iterates the Wright–Fisher transition to test the ancestral recurrence. The cases include missing alleles, additive traits and a population with zero additive variance and positive finite drift variance.
