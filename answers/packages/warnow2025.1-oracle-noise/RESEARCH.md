# SNP oracle assumptions and sources

[Warnow, Tabatabaee and Evans](https://doi.org/10.1089/cmb.2024.0710) specify binary level-1 networks and edge designations in Section 2.1.2. Section 4.2 allows singular tree-edge transition matrices and requires positive off-diagonal probabilities. A transmission edge copies the state. Section 5.3 discusses the sensitivity of unfiltered reconstruction to false positives. Theorems 4 and 5 and Corollary 1 supply the clean construction for complete split coverage with minimum cycle length five.

The joint law here records a DNA pattern and a call. Error constraints describe an unknown mechanism that is fixed across independent samples from a given model. The indistinguishable quartet laws use different admissible nuisance parameters, including different pattern-dependent false rates. [Chang, Proposition 3.1](https://doi.org/10.1016/S0025-5564(96)00075-2) concerns nonsingular transitions. The finite-branch calculation gives a failure of uniform recovery, while fixed finite lengths in the example give distinct raw laws.

## Statistical decisions

The count rule uses genuine and pooled false mass bounds. The contrast rule uses a common false acceptance probability and an absent split with positive raw probability. It does not need the identity of that split or a constraint tree. [Willson and Warnow, Section 3.2](https://doi.org/10.1093/bioinformatics/btag245) discuss an SNP pipeline using a constraint tree. The input with incomplete clean coverage is treated separately in [#1433](https://github.com/vltanh/phylogenetics-open-questions/pull/1433).

[Basu, Theorem 2.1 and Section 2.1.1](https://arxiv.org/pdf/1409.1534#page=5) gives the quantifier elimination principle and its effective form. For fixed rational polynomial model constraints, the projection describes attainability of the observable law. Strict inequalities distinguish this set from its closure. [Hoeffding, Theorem 2](https://doi.org/10.1080/01621459.1963.10500830) supplies a finite-sample tail bound. The Lean proof factors the moment generating function of independent trials and applies the bounded-variable estimate.

## Checks

Run `python3 -B checks/verify.py`. The [finite checker](checks/verify.py) enumerates internal and leaf states and sums their masses with rational arithmetic. It verifies the reset laws, exact finite-branch variation, count-filter risk and perturbations of the empirical split contrasts. The [Lean proof map](README.md) gives the dependencies and scope. The polynomial consistency result accepts any finite decision based on polynomial signs. The graph enumeration and quantifier elimination procedure are specified in the [paper](docs/paper.pdf).
