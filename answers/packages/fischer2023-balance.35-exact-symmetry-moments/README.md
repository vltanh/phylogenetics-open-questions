# Exact symmetry-node moments

**Claimed for fischer2023-balance.35.** Compute the expectation and variance of the symmetry nodes index under the uniform labelled tree model exactly. For every fixed order, the recurrence computes all moments through that order at every leaf count through (N) in quadratic arithmetic time and linear integer storage. Its input identity is Bóna and Flajolet's published symmetry-marked generating function. The dyadic moment table, the integer scaling and the complexity bound give the improvement requested on p. 221 of Fischer et al. [Question](https://doi.org/10.1007/978-3-031-39800-1_18) · [Generating function](https://doi.org/10.1239/jap/1261670685)

Read the [three-page paper](docs/paper.pdf), [TeX source](docs/paper.tex), [verification report](docs/REPORT.md), and [Palomar metadata](lean/palomar/SymMoments/formalization.yaml). The companion [variance PR](https://github.com/vltanh/phylogenetics-open-questions/pull/601) gives the asymptotic slope.

```sh
python3 checks/moments.py 1000
python3 checks/verify.py
```

The evaluator prints exact fractions. At 1,000 leaves their rounded values are 727.793766056743 (mean) and 104.968486262113 (variance). The ten [compared Lean statements](lean/palomar/SymMoments/Challenge.lean) build on the pinned Lean toolchain and pass Comparator with Lean, NanoDa and verified con-ron.
