# Simultaneous quartet tests under within-locus dependence

[Allman, Baños and Rhodes](https://doi.org/10.1186/s13015-019-0159-2) ask how to compensate for dependence between quartets pruned from the same gene trees. The [paper](docs/paper.pdf) answers this question with simultaneous comparisons of category frequencies.

A report `[i, j]` means the frequency of category `i` is strictly greater than that of `j`. Keep the star until a comparison is certified. Keep ray `r` while every certified comparison starts at `r`. Reject the tree-like null only when no ray survives. The reported models form a confidence set. A surviving ray can still be false.

```sh
python3 -B checks/directions.py examples/counts_trace.json --error 1/20
python3 -B checks/evidence.py examples/counts_trace.json --alpha 1/20 --fwer 1/20
```

The [first command](checks/directions.py) shares one familywise budget across the star and tree tests over time. The [second](checks/evidence.py) is a separate test of the broader cut model. It reports e-BH at a chosen bounded stop and cumulative familywise seed crossings. Allocate budgets before sampling. To combine familywise guarantees, add their budgets. The e-BH rejection set is valid at one chosen stop.

Input uses `quartets` for the fixed list of names and `loci` for a sequence of observations. At each locus include a mapping from the planned names to category indices in `{0,1,2}`. Plan omissions using only earlier complete loci. Keep category meanings fixed.

The tests use a fixed family of quartet label maps and histories of completed loci. False directions must be conditional inequalities at every history. Independent loci with fixed quartet marginals meet this assumption, and dependence between quartets within a locus is unrestricted. The guarantee concerns testing. Network reconstruction and gene-tree estimation require additional model assumptions.

[Lean proof map](docs/FORMALIZATION.md) · [Verification](VERIFICATION.md) · [Source archive](palomar-source.zip)
