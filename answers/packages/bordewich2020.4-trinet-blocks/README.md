# Constructing level-1 networks from sparse trinets at bounded treewidth

The third open question in §5.1 of the Dagstuhl seminar report asks for a fixed-parameter algorithm for reconstructing level-1 networks from nondense trinets. This result uses the treewidth of the taxon co-occurrence graph. The algorithm also maximizes the total weight of displayed constraints and constructs a network attaining that optimum. [Dagstuhl report, p. 150](https://doi.org/10.4230/DagRep.9.10.134) · [Manuscript](docs/paper.pdf)

The Python function maximize in code/solve.py takes parent-first bags, a list of parent indices with None at the root, and pairs of an ordinary network and a nonnegative integer weight. Constructors are in code/networks.py. Run this example from the package directory.

```python
import sys

sys.path.insert(0, "code")
from networks import fork, tip
from solve import maximize

constraint = fork(tip("a"), tip("b"))
score, network = maximize([("a", "b")], [None], [(constraint, 3)])
assert score == 3
```

Lean checks trace composition, decoding, key equality under orientation flips, the equal-binet obstruction, separator extensions for zero or one shared taxon, and conversion from incidence to primal decompositions. The weighted recurrence and its witness and feasibility statements take the general separator-extension theorem as a premise. The manuscript proves that theorem, connects the decorated coding to directed-network restriction, and gives the state enumeration and running-time bounds. [Lean proofs](lean/TrinetBlocks)

Run lake build from lean/ with the pinned toolchain. Lean, NanoDa, and verified Con-Ron accepted all 19 listed targets. [Formalization metadata](lean/palomar/TrinetBlocks/formalization.yaml) · [Source archive](submission.zip)
