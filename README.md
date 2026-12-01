# Exact Yule symmetry-node moments

**Claimed for fischer2023-balance.34.** For every positive leaf count the integer recurrence gives the mean and variance of the symmetry nodes index under Yule growth. It computes all sizes through (N) in quadratic arithmetic time for each fixed moment order. The limiting variance per leaf is at least (68/945). At 256 leaves the mean is 157.835367099787 and the variance is 29.359979873288, rounded from exact fractions. [Source question, Chapter 18](https://doi.org/10.1007/978-3-031-39800-1_18)

The finite algorithm uses powers of the number of ranked histories per unordered tree shape. Earlier fringe limit theorems give the asymptotic Gaussian law and linear variance limit. The note proves a quantitative nondegeneracy bound and gives a threshold separating Yule from uniform labelled trees with error of order (1/n). [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Verification report](docs/REPORT.md) · [Uniform variance](https://github.com/vltanh/phylogenetics-open-questions/pull/601) · [Exact uniform moments](https://github.com/vltanh/phylogenetics-open-questions/pull/603)

```sh
python3 checks/yule.py 256
python3 checks/verify.py
```

The evaluator prints exact fractions. The [Lean draft](lean/YuleSymmetry/Main.lean) has twelve implementation proofs with explicit holes. The [standalone Palomar metadata](lean/palomar/YuleSymmetry/formalization.yaml) records the compared targets. Compilation and kernel verification are pending.
