# Dominance and neutral drift of a quantitative character

**Literature.** Felsenstein proposed extending the heritability correction for drift of quantitative characters to loci with several alleles and dominance. Tachida and Cockerham subsequently derived within- and among-population variance components for arbitrary allele counts and dominance. Their follow-up identifies the five relevant one-locus quantities. This package specializes that theory to neutral Wright–Fisher sampling and connects it directly to Felsenstein’s local Brownian argument. [Original question, p. 486](https://pmc.ncbi.nlm.nih.gov/articles/PMC1762641/) · [Tachida and Cockerham 1987](https://doi.org/10.1016/0040-5809(87)90057-8) · [Tachida and Cockerham 1989](https://doi.org/10.1093/genetics/121.4.839) · [Paper](docs/paper.pdf) · [LaTeX](docs/paper.tex)

For an arbitrary symmetric matrix of diploid genotype values, sample m gametes independently from a founding population. The next Hardy–Weinberg mean is a quadratic function of the empirical allele frequencies. Its exact variance equals twice the additive variance divided by m, plus three explicit finite-size terms involving dominance. With m equal to twice the effective diploid population size, this gives the heritability correction. The exact expected bias vanishes for every founding law precisely when each heterozygote value lies at the midpoint of its two homozygote values.

The manuscript also bounds the differential bias of nearby founders, computes the expected mean after any number of neutral generations, and proves the Gaussian limit for independent one-generation branch increments when both founding laws approach the same limit. Long-time use of a constant Brownian rate requires additional assumptions on the stability of additive variance. Trait measurements on finite offspring samples have additional sampling noise.

## Lean and Palomar

The package builds. Nine of ten Challenge targets pass Lean, con-ron and nanoda. The manuscript proves the characteristic-function convergence for the independent branch contrast. Its aligned Lean theorem, `gaussian_contrast`, contains the single implementation `sorry`. Full Comparator verification and registry submission remain pending that proof. The Challenge uses the usual placeholders for all ten target statements. [Definitions](lean/Drift/Defs.lean) · [Proofs](lean/Drift/Main.lean) · [Challenge](lean/palomar/Drift/Challenge.lean) · [Solution](lean/palomar/Drift/Solution.lean) · [Metadata](lean/palomar/Drift/formalization.yaml)

| Manuscript | Compared Lean targets | Verification |
| --- | --- | --- |
| 1. Exact moments | `bias_component`, `sample_centered`, `exact_mean`, `exact_variance` | Three kernels |
| 2. Heritability and differential bias | `heritability_limit`, `near_frequency` | Three kernels |
| 3. Branch means and exact centering | `coalescence_step`, `finite_horizon`, `zero_drift_iff` | Three kernels |
| 4. Independent short branches | `gaussian_contrast` | Lean statement elaborates, proof open |

From the package directory, run these checks. The audit allows the designated open result and its Solution alias, and checks every other declaration against the three standard logical axioms.

```sh
python3 checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The Python check enumerates every count configuration for 30 combinations of population size, genotype matrix, and founding frequencies. It checks the one-generation mean and variance and iterates the full Wright–Fisher transition for two and three generations. Its cases include missing alleles, additive traits, one-allele populations and a population with zero additive variance and positive finite drift variance.

The standalone source branch is `packages/felsenstein1973.2`. From its root, the project path is `lean`, with `palomar/Drift/comparator.json` and `palomar/Drift/formalization.yaml` relative to that project. [Contributions](docs/CREDITS.md)
