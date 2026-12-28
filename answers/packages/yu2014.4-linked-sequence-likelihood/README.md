# Direct likelihood inference for reticulate histories with linked nucleotide sites

**Claimed. AI reviewed and Lean verified.** [Yu et al., Eq. (1) and Discussion](https://doi.org/10.1073/pnas.1407950111) ask for network inference directly from sequence alignments. The [paper](docs/paper.pdf) integrates the genealogy shared by all sites of each locus and optimizes the resulting joint likelihood across a finite family of rooted network topologies.

The model uses four-state JC69 with specified rational rates of attenuation in coalescent time. Parent choices are independent for lineages arriving at a hybrid. Loci are independent and internally nonrecombining. Branch lengths and inheritance probabilities can be shared or locus-specific. Each likelihood is a rational polynomial in inheritance and transformed lengths $z=e^{-t/D}$, where $D$ is the denominator of the rate. A rational search gives any positive additive tolerance in likelihood. The guarantee does not require that a finite-time maximizer exists.

For three samples the profile count is at most $(s+1)^3$ for a locus of length $s$. Larger sample sizes and many free parameters can still make the calculation expensive. The [literature guide](docs/RELATED.md) distinguishes full-locus inference from marker integration and composite objectives.

## Example

Run this from the package root with Python 3.10 or later. The observations in each tuple correspond to taxa A, B and C. In the hybrid network B inherits from the A side with probability `g`. For comparison each tree has a named cherry and unrestricted terminal and internal durations with common rates across the loci.

```python
from fractions import Fraction as Q
from itertools import combinations
import sys
sys.path.insert(0, "code")
from algebra import bernstein_upper, maximize, variable
from sequence_ml import Arc, Network, Node, joint, trio

loci = [((0, 1, 2), ("AA", "AA", "CC")), ((0, 1, 2), ("CC", "AA", "AA"))]
a, b, c, d, g = map(variable, "abcdg")
scores = {}
for pair in combinations(range(3), 2):
    tips = tuple(Node(Arc(3 if i in pair else 4, x)) for i, x in enumerate((a, b, c)))
    scores[pair] = joint(Network(tips + (Node(Arc(4, d)),)), loci)
h = Q(31, 32)
hybrid = joint(trio(h, h, Q(1, 8), g), loci)
fit = maximize({"hybrid": hybrid}, Q(1, 10**10))
assert fit.gap <= Q(1, 10**10)
assert fit.point == {"g": Q(1, 2)}
assert max(map(bernstein_upper, scores.values())) < fit.likelihood
```

The [example and integration tests](docs/REPORT.md) give the exact bounds and an independent check by conditional pruning. The [likelihood code](code/sequence_ml.py) handles arbitrary increasing parent lists, either one parent or a pair per nonroot vertex. [Optimization](code/algebra.py) accepts model scores indexed by any candidate names. `grid` searches common subdivisions and `maximize` bisects selected boxes. Both return a feasible value and a global upper bound. Check `fit.gap` when a split limit is used.

## Common ages

Continuing the example, fix a vertex ranking and start with unit transforms on all finite edges. Include the root last in the rank tuple. The `ranked` function takes a common multiple of the finite-edge clock denominators. An interval with coordinate `z` has duration `-D log(z)` for this common denominator `D`. Equal ranks allow a zero duration.

```python
from sequence_ml import ranked
age = variable("age")
template = trio(1, 1, 1, g)
network = ranked(template, (0, 0, 0, 1, 2, 2, 3), (h, h, age), 2)
timed = joint(network, loci)
assert timed == joint(trio(h, h, age, g), loci)
```

Keep the same denominator and gap variables across loci for shared times. If a variable cancels from a score, any of its admissible values gives that same score. Parameters affecting rates remain fixed.

- [TeX](docs/paper.tex), [proof map](docs/FORMALIZATION.md), [credits](docs/CREDITS.md) and [verification](VERIFICATION.md)
- [Lean library](lean/SequenceML.lean), [Challenge](lean/palomar/SequenceML/Challenge.lean), [Solution](lean/palomar/SequenceML/Solution.lean) and [Comparator](lean/palomar/SequenceML/comparator.json)

The-Anh Vu-Le directed the research. Codex assisted with the mathematical arguments, literature checks, formalization, software and manuscript.
