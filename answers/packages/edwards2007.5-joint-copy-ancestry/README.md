# Species tree inference with linked sequences, gene flow and changing copy number

**Claimed** for [edwards2007.5](../../../questions/edwards2007.5.json) and [liu2008.2](../../../questions/liu2008.2.json).

A finite population model uses several sampled sequences per species and allows incomplete lineage sorting, hybridization, migration, gene transfer, duplication and loss in the same family. Family likelihoods marginalize shared ancestry across linked sites. A pair recursion gives a rooted cluster estimator with exponentially decreasing error when each marked pair retains enough vertical ancestry. A separate affinity bound compares full sequence likelihoods over a finite family of candidate histories.

## What the model assumes

A joint generative and inference model in discrete generations with finite populations and copy capacity, variable occupancy, repeated gene flow and transfer from contemporaneous populations. The cluster guarantee uses independent binary marker families, homogeneous mutation attenuation, a vertical meeting schedule and an explicit positive gap. The likelihood allows other event regimes. Distinguishing mechanisms with identical parental maps is impossible from these observations.

For the recovery theorem, every pair of marked copies must retain a fraction $c$ of its vertical parent law. The requirement concerns these pair marginals, so other loci can change often. Under the meeting schedule in the [paper](docs/paper.pdf), the method reconstructs the smallest common cluster of each pair from signed sequence comparisons. Absence contributes zero. Sites sharing one genealogy cannot be counted as independent families.

## Reproducing the example

From this directory, run `python3 -B checks/verify.py`. The [example](checks/ancestry.py) uses an exact posterior on rooted cherries. Keys are integer slot addresses. Present observations are tuples of bits, `None` means observed absence and omitted slots are unobserved.

```python
from checks.ancestry import posterior
family = {0:(1,1), 2:(1,1), 4:(1,1), 6:(1,1), 8:(0,0), 10:(0,0)}
probabilities = posterior([family])
assert max(probabilities, key=probabilities.get) == "AB"
```

Lean verifies finite likelihood operations, linked-site projection, explicit copy events, transfer of a vertical meeting schedule, the moment recursion, pairwise perturbation, concentration, cluster decoding and the likelihood comparison. Population assignment to a tree, interpretation of the meeting schedule, assembly of the tree from its clusters and arithmetic costs are in the paper. Executable examples use exact rational arithmetic.

See the [source](docs/paper.tex), [proof correspondence](docs/FORMALIZATION.md), [verification guide](VERIFICATION.md) and [license](LICENSE).
