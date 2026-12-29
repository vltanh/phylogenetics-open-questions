# Joint likelihood search on species networks with recombination between ordered sites

**Claimed. AI reviewed and Lean verified.** [Yu et al., Discussion, p. 16453](https://doi.org/10.1073/pnas.1407950111) ask how to allow dependence between loci and recombination within them. The [paper](docs/paper.pdf) gives a likelihood for a finite alignment with a crossover rate at every gap. Each arriving chromosome chooses a parent at hybridization. Recombination can separate sites before that choice, and coalescence can join chromosomes carrying disjoint sites.

The model integrates the joint ancestry under the network coalescent with uniform JC69 refresh. A finite linear system solves the ancestral population exactly. Conditional Poisson sums on finite edges have computable error bounds. A product grid finds a setting within any prescribed positive absolute likelihood tolerance of every competitor in a finite family of network topologies with bounded parameter rectangles. The parameters include edge durations, inheritance probabilities, gap rates and the positive refresh rate.

## Example

Run with Python 3.10 or later from the package root. The first calculation starts in the ancestral population. The second compares a hybrid pulse with its single-parent alternatives on the same alignment.

```python
from fractions import Fraction as Q
import sys
sys.path.insert(0, "code")
from linked import Alignment, Engine, Model
from search import discrete_fit
from example import hypotheses

net = Model((), (0, 0), (), (), (1,), Q(1, 2))
data = Alignment.from_rows(("AA", "AA"))
estimate = Engine(net, data).evaluate(0)
assert (estimate.value, estimate.radius) == (Q(229, 8704), 0)

data = Alignment.from_rows(("AA", "AC"))
best, trials = discrete_fit(hypotheses(4), data, 65)
assert best.name == "pulse"
assert best.trial.lower > max(trials[x].upper for x in ("left", "right"))
```

[The evaluator](code/linked.py) takes integer or `Fraction` parameters. Rows index samples and columns index sites. A question mark omits a cell. Arc times follow the order of the parent tuples. Each `gamma` entry at a hybrid vertex is the probability of the first parent. A single-parent vertex ignores its entry. Use `evaluate(m)` for exact ancestral elimination or `evaluate(m, k)` for a finite root horizon. The [search module](code/search.py) exposes continuous regions, grid tolerances, pointwise trials and upper bounds. Compare the same observed cells and a common experimental design throughout.

The state space and grid can grow rapidly. The guarantee concerns absolute likelihood error on specified domains. It does not imply statistical identifiability, a molecular clock or a practical whole-genome runtime.

- [Manuscript source](docs/paper.tex), [proof map](docs/FORMALIZATION.md), [checks and examples](docs/REPORT.md), [credits](docs/CREDITS.md) and [verification](VERIFICATION.md)
- [Lean project](lean/LinkedNetwork.lean), [Challenge](lean/palomar/LinkedNetwork/Challenge.lean), [Solution](lean/palomar/LinkedNetwork/Solution.lean) and [Comparator](lean/palomar/LinkedNetwork/comparator.json)

The-Anh Vu-Le directed the research. Codex assisted with the mathematics, literature review, implementation, manuscript and formalization.
