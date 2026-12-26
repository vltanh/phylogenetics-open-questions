# Exact costs for choosing an alignment refinement split

The [manuscript](docs/paper.pdf) gives the exact signed-cut formulation
for one-column profiles. A binary alphabet is tractable under fixed
weighted scoring. Three letters suffice for Max-Cut hardness. With two
columns and a common guard, the fixed four-letter construction uses
binary pair weights and forbids adjacent opposite gaps. Its optimum is
16 times the number of input edges minus the maximum cut size. A second
construction uses unit weights with a growing alphabet and input metric.
Whether selective grouping speeds up full alignments remains open.

The [exact solver](algorithm/solve.py) accepts rational strings and integers.
Run it without arguments for the triangle example. Its one-column optimum
is 19, and `--guarded` gives the two-column optimum 46.

```sh
python3 algorithm/solve.py examples/binary-example.json --binary
python3 algorithm/solve.py examples/counts-example.json --counts
python3 algorithm/solve.py --unweighted-guard
```

Run `lake build` in `lean/`. The 51 [verified targets](lean/palomar/BestSplitCuts/comparator.json)
cover the full legal path lists, literal costs, weighted and unweighted
reductions, and residue metrics. The manuscript gives the complexity
argument and proves the count-vector formula.

The [standalone archive](submission.zip) includes the paper, reference
solver, examples and Lean package. Verify it with
`sha256sum -c submission.sha256`.
