# Weighted softwired parsimony with fixed and fitted tree probabilities

[Paper](docs/paper.pdf) · [LaTeX](docs/paper.tex) · [Theorem map](docs/theorem-map.tsv) · [Scope](COVERAGE.md) · [Sources](RESEARCH.md) · [Verification](docs/AUDIT.md)

The site criterion of [Bryant, Fischer, Linz and Semple](https://doi.org/10.1016/j.jtbi.2017.01.013) maximizes the product of a displayed tree's weight and its character likelihood. In the symmetric no-common-mechanism model on $r$ letters, minimize

$$
p_i(t)-\log_r w_i(t)
$$

over trees of positive weight, where $p_i(t)$ is the ordinary parsimony count. Add the minima across sites to compare networks. This gives a **claimed resolution** of `bryant2017.1`. An additive correction preserves ties. No multiplier on the unshifted counts can reproduce every ranking, even on positive scores.

Uniform weights within each network add $\log_r |S|$ per site for display set $S$. The [quartet](docs/paper.pdf) illustrates how this can reverse the network ranking. If a single probability vector is estimated across sites, minimizing over the selected tree labels instead incurs the alignment length times the entropy of the label frequencies.

## Score a table

From the package directory with Python 3.10 or later, run

```sh
python3 -B checks/score.py checks/example.json
python3 -B checks/shared.py checks/shared.json
python3 -B checks/verify.py
```

[Fixed weights](checks/score.py) takes `states` and a list of `sites`. Each site is a list of records with string `tree`, nonnegative integer `parsimony` and exact `weight` as an integer or a fraction or decimal string. Each site must have total weight one. Repeated names sum their weights and must agree on parsimony. The reported ordinary parsimony uses all listed labels. The likelihood excludes zero weights. The example gives $1/64$ for the network against $1/32$ for its first displayed tree alone.

[Shared weights](checks/shared.py) takes a nonempty list of site dictionaries on common tree names with nonnegative integer scores. It fits a distribution over the entire simplex. It returns every maximizing distribution and a witness selection for each. In the four-state example, the point masses and the uniform distribution tie.

## Verification

The [Lean project](lean/) covers the tree calculation, embedded network maximum, ranking and fitted-weight statements. See the [Comparator configuration](lean/palomar/WeightedSoftwired/comparator.json) and [verification instructions](docs/AUDIT.md). The [source archive](palomar-source.zip), [checksum](palomar-source.zip.sha256) and [package manifest](MANIFEST.sha256) support independent replay.
