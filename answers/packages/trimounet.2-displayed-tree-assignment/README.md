# Assigning loci to displayed trees of a level-1 network

For [trimounet.2](../../../questions/trimounet.2.json), the assignment chooses an embedded tree for each locus and keeps a common orientation of the partially directed network. Tied embeddings retain their parent choices. Exact local marker scores and whole-alignment profiles answer different fit questions.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source question and prior work](docs/RESEARCH.md)
- [Proof map and verification](docs/FORMALIZATION.md), [Lean project](lean/README.md) and [source bundles](SUBMISSION.md)
- [Local marker assignment](src/assignment.py) and [whole-alignment assignment](src/global_assignment.py)

## Using the assignment

The input is a graph with integer vertices, fixed arcs, pairs of endpoints with undetermined direction, and leaf labels. The example below uses the network in the manuscript. Run it from this directory with Python 3.10 or later.

```sh
PYTHONPATH=src python3 -B - <<'PY'
from fractions import Fraction as F
from global_assignment import Model, assign, embeddings, usage

arcs = ((0, 1), (0, 3), (1, 2), (1, 5), (2, 6), (3, 4), (3, 7), (4, 8))
trees = embeddings(arcs, ((2, 4),), dict(zip("ABCD", range(5, 9))))
root = (F(1, 2), F(1, 2))
kernel = ((F(3, 4), F(1, 4)), (F(1, 4), F(3, 4)))
model = Model((root,), (kernel,))
loci = [[dict(A=0, B=1, C=0, D=1)], [dict(A=0, B=0, C=1, D=1)]]
table = assign(trees, loci, model)
value, ties = table.optimize()
print(value, ties)
reference = model.profile((("A", "B"), ("C", "D")), loci[0])
print(table.unconstrained(0).interval_ratio(reference))
retained = table.confidence(F(1, 20))
if retained:
    print(usage(retained, lambda d, h: h.uses((2, 4)) or h.uses((4, 2))))
PY
```

An orientation bit of zero preserves the listed order of an unresolved pair. One reverses it. The keys of `ties` are the maximizing orientations. Each value gives the allowed displays per locus. Select any member at each locus within a single key. The displayed tree is nested by children and the parent arcs identify its embedding. The score is a product of the locus profile likelihoods. Missing labels in a column are unobserved. The coverage mask may differ by site and must be fixed independently of the observed states.

For unrestricted stochastic rows, `Model.grid(k, m)` uses positive rational rows with denominator `m > k`. Its fit ratio interval bounds the comparison of continuous optima. The parameter and switching enumerations can grow exponentially. For binary orientations and sums of local topology losses, `compile_profiles` and `optimize` avoid switching enumeration.

## Interpreting the output

`confidence` requires a candidate family fixed independently of the test data and the single displayed-tree likelihood model. An empty result rejects that family at the stated level. On a nonempty result, `usage` reports whether omission everywhere and use everywhere are each feasible. If both answers are false, the retained joint assignments all require both states. The [worked checks](checks/global_checks.py) give identified, ambiguous and conflicting examples. The separate triplet test assumes independent held-out true gene-tree triplets under a displayed-guide coalescent law. Neither test guarantees identification of an event type when its observable distribution is shared.

For a fixed upper bound on incorrect triplet calls, `robust_support(left, right, third, replacements)` returns a conservative rational p-value. Each focal count is compared with the third count. The underlying held-out calls must be independent across loci, with a common mean for each contrast. Errors within the budget can depend on all the calls.

Run `python3 -B checks/verify.py` for the exact synthetic checks and `python3 -B checks/sync_palomar.py --check` to check the Lean interfaces.
