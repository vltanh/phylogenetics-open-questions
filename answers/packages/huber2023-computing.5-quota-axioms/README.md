# Decisive coalitions and optimal repairs for consensus of 1-nested phylogenetic networks

**Claimed** for `huber2023-computing.5` in [Huber, Moulton and Spillner, Section 6](https://doi.org/10.7155/jgaa.00633). The inputs are compressed 1-nested networks on common labelled taxa. Each voter supplies one network. A set pair records the strict and nonstrict descendants of one vertex. A pair is ordinary if its nonstrict part is empty and reticulate otherwise.

## Which voters can decide a feature?

Assume that the output is compatible, a constant profile returns its common ballot, and features of the same kind with the same supporters receive the same decision across profiles. On at least three taxa these rules correspond uniquely to families of winning coalitions satisfying the following conditions.

* Ordinary winners intersect pairwise.
* Reticulate winners intersect three at a time. The full electorate wins for reticulate pairs.
* Every superset of a reticulate winner wins for ordinary pairs.

The last condition ensures that each accepted reticulate pair carries its required ordinary pair, called its stem. Among anonymous rules the greatest result under inclusion uses strict support above $1/2$ for ordinary pairs and $2/3$ for reticulate pairs. Invariance under replacing any two ballots by their intersection, together with unanimity, characterizes strict consensus.

## Example

The [input file](algorithms/example.json) represents the networks in the paper's figure. Run the [rational implementation](algorithms/consensus.py) from this directory.

```sh
python3 -B algorithms/consensus.py algorithms/example.json
python3 -B algorithms/consensus.py algorithms/example.json --add-cost 2 --drop-cost 1
```

Under the strict quotas $(3/4,2/3)$, both the reticulate pair $\left(\{0\},\{1,2\}\right)$ and its stem have support $3/4$. The former passes and the latter fails. The default unit prices tie, so the program inserts the stem. The second command instead drops the reticulate pair at cost one. For per-pair prices use `mixed(system, add, drop)` with rational-valued functions on pairs.

The fields `raw_universally_valid` and `uniform_fixed_size_valid` test different conditions. The former covers all weights and electorate sizes. The latter concerns uniform weights with the supplied number of voters. For a particular input, inspect `raw_compatible` and `repairable`. The program reports a minimum-cost repair when both the completion and pruning are compatible. It accepts string or integer taxon labels and exact rational strings for weights and quotas.

## Materials

* [Paper](docs/paper.pdf), [LaTeX](docs/paper.tex) and [scope and source analysis](docs/REPORT.md)
* [Proof map](docs/FORMALIZATION.md), [theorem table](docs/theorem-map.tsv) and [Lean library](lean/QuotaConsensus.lean)
* [Verification](docs/VERIFICATION.md), [Comparator](lean/palomar/QuotaConsensus/comparator.json) and [project coordinates](PALOMAR.md)
* [Source archive](submission.zip), [checksum](submission.zip.sha256) and [manifest](MANIFEST.sha256)
