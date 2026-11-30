# Logarithmic parsimony versus linear convex character requirements

For each fixed alphabet size $r\ge2$, every unrooted binary phylogenetic tree on $n$ leaves requires $\Theta(\log n)$ characters to be the unique maximum-parsimony tree and $\Theta(n)$ characters to be the unique tree on which they are homoplasy-free. The constants are uniform over tree shapes. This answers the growth-rate question in Steel and Penny, §9.4, p. 168, catalogued as `steel2006.3`. [Original question](https://doi.org/10.1093/acprof:oso/9780199297306.003.0009)

The published binary maximum-parsimony construction supplies the logarithmic upper bound. The companion manuscript proves a uniform lower bound from the number of cherries. The exact homoplasy-free minimum is $\lceil(n-3)/(r-1)\rceil$ for sufficiently large $n$ at every fixed $r$, with the threshold uniform over tree shapes. For binary characters the minimum is $n-3$. [Chai and Housworth](https://doi.org/10.1007/s11538-010-9579-3) · [Bordewich and Semple, Theorems 1.1–1.2](https://www.math.canterbury.ac.nz/~c.semple/papers/BS15a.pdf#page=2)

## Lean verification

| Target | What it proves |
| --- | --- |
| `row_bound` | Abstract counting bound assuming the two swap properties. |
| `cherry_row_bound` | Finite cherry bound assuming the size of the representative set. |
| `convex_budget` | Aggregate coverage under explicit budget and alternative-candidate hypotheses. |
| `uniform_convex_budget` | Uniform internal-edge inequality under coverage and edge-count hypotheses. |
| `split_defines` | Equality of candidates from split containment, equal cardinality, and injectivity. |

All five targets passed the pinned Lean build, axiom audit, and Comparator with the default Lean kernel. The [manuscript](docs/paper.tex) gives the concrete tree arguments and cites the upper constructions. The shipped Comparator configuration also enables NanoDa.

```sh
python3 checks/verify.py
cd lean
lake build
lake comparator --config=palomar/CharacterGrowth/comparator.json
```
