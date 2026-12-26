# Minimum-Colless shapes and dyadic entropy

For $n=2^h+s$, the count of unordered rooted binary shapes minimizing Colless is a binomial sum. Its coefficient at order $j$ counts admissible $s$-leaf cores with exactly $j$ occupied branching levels. The same formula counts corrected-Colless minimizers at fixed $n$. [Manuscript](docs/paper.pdf) · [TeX source](docs/paper.tex)

At a fixed dyadic marked proportion $x$, the logarithmic count divided by the base slot count converges to $H(x)$. The limit is symmetric and positive in the interior. At $x=2^{-k}$ it is asymptotic to $2^{-k}\log k$, whereas the Takagi expression for the minimum score is $k2^{-k}$. The prefix-sum recurrence gives the exact counts and finite bounds on the entropy at these proportions. The evidence concerns dyadic rays. [Coronado et al., Corollary 4 and Section 5](https://doi.org/10.1007/s00285-020-01488-9)

The standalone Lean project verifies the analytic limit arguments under explicit counting hypotheses, the compressed-row inequalities, and the exact Takagi value. The manuscript supplies the combinatorial inputs and the endpoint asymptotic. [Formalization scope](docs/AUDIT.md) · [Comparator](lean/palomar/CollessCore/comparator.json)

## Reproduction

Run from the package directory. In the extracted archive the Lake project is at the archive root.

```sh
python -B checks/check.py
python -B checks/review.py
cd lean
lake build
lake env lean scripts/Audit.lean
```
