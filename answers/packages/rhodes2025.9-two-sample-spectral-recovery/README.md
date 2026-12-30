# What repeated sampling reveals inside a phylogenetic blob

[Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex) · [Lean statements](lean/palomar/SpectralRecovery/Challenge.lean) · [Proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md)

[Rhodes, Baños, Xu and Ané, Section 7.3](https://doi.org/10.1016/j.aam.2024.102804) describe a four-taxon network in which a single copy from the hybrid taxon can conceal a funnel of arbitrary level. The question is what repeated sampling reveals.

| Inheritance | Identifiable structure with enough hybrid copies and one copy per exterior taxon |
| --- | --- |
| Independent | The populations ancestral to the hybrid in each time interval, their rates, the stochastic transitions between intervals and the exterior contact locations. With positive durations these give the full directed, dated blob even for tied rates or simultaneous events. |
| Common | The probability distribution of rate curves along the shared path, marked by the exit port. Different positive-duration networks can have the same distribution. |
| Displayed tree | The exit mixture and exterior geometry. The hybrid copies travel together. |

Zero-duration hybrid edges can obscure branching within an instantaneous transition. With independent inheritance, the effective transition probabilities remain observable. The [switched networks](lean/SpectralRecovery/SwitchData.lean) illustrate a separate limitation of pair sampling. They agree for two hybrid copies on entire metric genealogies with the exterior samples, yet a single nucleotide site separates them with three hybrid copies.

## Pair law

For positive durations and distinct event ages, the signed jumps in the exponential coefficients characterize the pair-time law. In the independent model they detect every hybrid age and genuine population join even at equal rates. With unchanged unary subdivisions suppressed, only finitely many alternatives share the law. A trackable source has a unique minimal realization. In particular, distinct rates suffice for reconstruction even against reduced mixing competitors with rate ties.

Given at most $B$ ancestral population edges including the root stem, a linked block of $(2B-1)(2B)-1$ sites determines this pair spectrum. The [exact decoder](checks/spectral_decoder.py) illustrates the local Prony calculation on equally spaced rational density values within a known epoch.

## Observation model and formal scope

The criteria concern exact population laws under fixed positive population rates and a common clock. The sequence statements use conditionally independent Jukes–Cantor sites sharing the same genealogy. A global unknown clock leaves ages and rates in mutation-time units. The general sample and block bounds are sufficient and can be very large. They give no accuracy guarantee for an inferred network from finitely many loci.

Lean verifies the pair recursion, integration and inversion, finite mixed-moment tests, switch and site calculations, and extraction of the marked population system from ordered merger experiments. The [sequence implications](lean/SpectralRecovery/JointLayers.lean) take the ordered waiting histories and shared measurable prefix readings as inputs. The paper derives those inputs from the coalescent, constructs the path cohorts, bounds the required number of copies and interprets the recovered graph. The [formalization metadata](lean/palomar/SpectralRecovery/formalization.yaml) records the precise scope.

The-Anh Vu-Le directed the research.
