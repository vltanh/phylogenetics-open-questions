# Sharp absolute approximation for q-MAXRTC

For exactly $q$ internal vertices, the best uniformly guaranteed fraction of total nonnegative triplet weight is $(1-c_q^{-2})/3$. Here $c_{2h-1}=h$ and $c_{2h}=h-1+3/\sqrt5$. The optimum-relative ratio for each resolution remains open. [Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex)

The journal gives the lower guarantee for odd resolutions. The companion even-resolution manuscript supplies the improved even lower guarantee and a weighted conditional-expectation algorithm. The sharpness argument bounds the resolved mass over arbitrary multifurcating skeletons. It identifies the extremizing shapes and attachment masses. [Journal, Theorem 3.3](https://doi.org/10.1016/j.ic.2023.105082) · [Even-resolution lower bounds and weights](https://github.com/vltanh/phylogenetics-open-questions/blob/2e1bab4a87cbe8eae0b129d32c5c1f4b9c18f75b/answers/packages/jansson2023.1-even-resolution-approximation/docs/paper.tex)

The finite root knapsack gives the best absolute fraction at a fixed taxon count. The solver labels an attaining shape by exact conditional expectations. Its JSON input uses keys `n`, `q`, and `triplets`. Each row is a cherry pair, an outgroup, and a nonnegative rational weight. Labels are integers from zero through `n - 1`, and the fraction requires at least three taxa.

```sh
python -B checks/finite.py < input.json
python -B checks/check.py
python -B checks/review.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

The extracted archive has the Lake project at its root. Lean verifies the local exchange and root optimizations, the sharp reduced-skeleton budget and equality cases, and the limit from the finite-profile bounds. [Verification scope](docs/REPORT.md) · [Comparator](lean/palomar/SharpSmall/comparator.json)
