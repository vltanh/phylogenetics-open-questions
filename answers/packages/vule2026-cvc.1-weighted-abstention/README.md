# Calibrating votes and abstentions in constrained cluster ensembles

On a chain of cliques, the votes of a partially covering clustering
rank the full voters by their agreement on covered bridges. The rule
learns from the graph it partitions. Under the stated vote law, the
weighted partition is more likely to be exactly right than inclusive
majority for at least five bridges. Majority wins on shorter nonempty
chains. The expected fraction of correct bridge decisions tends to
90% under weighting and is 77.1% under majority. Both probabilities
of perfect recovery tend to zero.

The [draft](docs/paper.pdf) and [TeX source](docs/paper.tex) give the
assumptions, including the orientation of the reference and the tie
rule. The separate WCC theorem uses independent held-out graph edges.
Neither model predicts performance for arbitrary dependent clusterings.

The [proof map](docs/REPORT.md) relates the arguments to the
[Lean project](lean/README.md). The [standalone source](cvc-votes-palomar.zip)
contains the Lake project at its root. This is an AI-assisted research
draft with an AI self-review.

Run the following commands in this directory with Python 3 and PyYAML.

```sh
python3 checks/verify.py
python3 checks/chain.py
python3 checks/package.py
sha256sum -c MANIFEST.sha256
(cd lean && lake build)
python3 checks/comparator.py
```

The comparison uses the pinned Lean tools and locally built artifacts.
To compare an extracted project, run `lake build` in it and pass the
project directory as the argument to `checks/comparator.py`.
