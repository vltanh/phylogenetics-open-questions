# Worst-case triplet consistency at levels three and higher

**Claimed, vaniersel2009.8.** For every fixed level, the worst guaranteed fraction is the maximum of finitely many explicit rational cubic functions of generator-side masses, up to an affine rescaling. It is real algebraic. For increasing level k, its deficit from one has sharp order 1/k. A two-path construction and a finite upper computation give **121/183 ≤ τ₃ ≤ 497/660**. The leading asymptotic constant remains open. [Paper](docs/paper.pdf) · [TeX](docs/paper.tex) · [Journal problem, §5 item 3](https://doi.org/10.1109/TCBB.2009.22)

The original input is an arbitrary set of rooted triplets, with the denominator equal to its size. The network may use different switchings for different triplets. Byrka et al.’s published full-set relabelling theorem transfers an extremal topology to such inputs. Their finite recurrence is exact at level one, and their level-two construction guarantees 0.61. Van Iersel, Kelk and Mnich prove the complete full-set threshold k=n−1. The earlier repository manuscript byrka2010.1 already proves the finite generator recurrence at every fixed level and has a checked Lean representation. This paper uses that recurrence for the new higher-level bounds, level-three extremal computation, and limiting optimization. [Prior repository manuscript and PR](https://github.com/vltanh/phylogenetics-open-questions/pull/51) The separate level-two value is tracked as vaniersel2009.7. [Relabelling theorem](https://doi.org/10.1016/j.jda.2009.01.004) · [Full-set threshold](https://doi.org/10.1142/S0219720009004308)

## Reproduce the exact finite calculations

Use Python 3.10 or newer and a C++17 compiler. Run in a scratch directory with `package` pointing at this package's absolute path.

```sh
python "$package/checks/generators.py" 3 > coefficients.txt
c++ -O3 -std=c++17 -Wall -Wextra -pedantic "$package/checks/extremal.cpp" -o extremal
./extremal 1 45 < coefficients.txt
./extremal 2 24 < coefficients.txt
./extremal 3 12 recipe.txt < coefficients.txt > level3.csv
python "$package/checks/check_recipe.py" 3 12 level3.csv recipe.txt
python "$package/checks/verify.py"
```

Generator enumeration lists rooted acyclic binary directed multigraphs in topological order, tests vertex deletion connectivity and quotients by kind-preserving vertex permutations. The coefficients come from marking positions, enumerating all switchings, and counting distinct resolved triplets. The C++ program uses exact integer arithmetic. Its optional traceback specifies a canonical generator and ordered sizes for all hanging networks, referring recursively to smaller rows. The single-root split has generator ID −1. The published generator totals of 1, 4 and 65 are recovered.

The three saved tables reach 45, 24 and 12 taxa. For all 10 level-three traceback rows an independent switching calculation reproduced the objective. Direct exhaustive enumeration of ordered exits and compositions agrees for three through five leaves at each of levels one through three. An independent implementation of the published level-one recurrence agrees in all 43 sizes. Further checks covered 280 randomly weighted generator decorations, three rational guarantees, and the convex endpoint inequality on integer compositions. [Level-three table](checks/level3.csv) · [Traceback](checks/level3.recipe)

The four-page PDF built. Palomar metadata validation, v0.4 schema validation, static Lean source inspection and shared-definition synchronization passed. The Lean library models rooted DAGs, level blocks, switchings, generator decorations, finite scores, and algebraic limiting ratios. Its ten theorem proofs remain explicit holes. Challenge mirrors the declarations and Solution forwards to the library. Lean compilation, kernel audit, Comparator execution and registry submission are deferred. The algorithmic running-time proof and executable experiments are in TeX and Python/C++.

The catalogue cites journal §5 item 3, p. 678. The accessible author preprint states the broader level-two-and-higher formulation under “Bounds,” item 6 of its conclusion. The preprint and journal have different numbering. [Author preprint](https://arxiv.org/abs/0707.2890)
