# Fitting whole gene trees on species networks with positive likelihood circuits

**Claimed. AI reviewed and Lean verified.** [Yu et al., pp. 16449 to 16450 and 16453](https://doi.org/10.1073/pnas.1407950111) identify repeated parameter fitting during topology search as a bottleneck. The [paper](docs/paper.pdf) compiles the whole-gene-tree likelihood into a reusable positive arithmetic circuit. Each population with $r$ entering lineages uses a Bernstein curve of degree $\binom r2$ in $e^{-t}$. Loci are independent, and alternatives within a locus are averaged before multiplication.

- A forward and reverse pass give simultaneous updates for branch lengths and inheritance probabilities. Any changed update from interior parameters strictly increases the likelihood in exact arithmetic.
- Box upper bounds can discard regions of any candidate. An interior grid with $k+1$ values per coordinate incurs log-likelihood loss at most $\sum_\ell v(\binom{n_\ell}2+n_\ell)/(k+1)$ against a positive competitor with $v$ nonroot vertices and $n_\ell$ samples per locus.
- For dated observations on a common clock, fixing the order of events reduces age optimization to limiting corners. An explicit perturbation controls the loss when a boundary order is infeasible.

These are scaling results for repeated evaluations and finite candidate families. Building the circuit, searching a large grid and enumerating dated event orders can still be expensive. The [experiments](docs/REPORT.md) distinguish repeated data, distinct gene trees and the common-clock case. The [literature guide](docs/RELATED.md) describes previous implementations and benchmarks.

## Example

Run from the package root with Python 3.10 or later. Taxon 1 inherits from the side of taxon 0 with probability `g`. Coordinates `x` and `y` are exponentials of negative coalescent durations above the two possible parental joins.

```python
from fractions import Fraction as Q
import sys
sys.path.insert(0, "code")
from genes import Compiler, trio
from tape import Tape

tape = Tape()
build = Compiler(tape)
net = trio()
observations = (((0, 1), 2), ((1, 2), 0), ((0, 2), 1))
a, b, c = [build.locus(net, (0, 1, 2), [tree]) for tree in observations]
counts = {a: 5, b: 3, c: 1}
joint = tape.joint(counts)
x = {"g": Q(1, 2), "x": Q(1, 2), "y": Q(1, 2)}
y = tape.step(x, counts)
assert tape.forward(y)[joint] > tape.forward(x)[joint]
label, point, score = tape.grid({"hybrid": joint}, 4)
assert score == Q(3125, 14348907)
```

[Gene-tree compilation](code/genes.py) assigns labelled leaves to vertices, with multiple samples allowed per vertex. [Circuit search](code/tape.py) takes a mapping from candidate names to output registers. `search` returns the best tested point, its score and the remaining upper bound. Check that bound when the split budget is limited. [Dated inference](code/dated.py) enumerates compatible histories, orders and corner scores for contemporaneous tips.

- [TeX](docs/paper.tex), [proof map](docs/FORMALIZATION.md), [credits](docs/CREDITS.md) and [verification](VERIFICATION.md)
- [Lean library](lean/WholeGeneML.lean), [Challenge](lean/palomar/WholeGeneML/Challenge.lean), [Solution](lean/palomar/WholeGeneML/Solution.lean) and [Comparator](lean/palomar/WholeGeneML/comparator.json)

The-Anh Vu-Le directed the research. Codex assisted with proofs, literature checks, implementation, formalization and the manuscript.
