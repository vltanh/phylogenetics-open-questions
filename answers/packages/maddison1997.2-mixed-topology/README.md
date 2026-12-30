# Inferring species trees with deep coalescence, duplication and transfer

The [paper](docs/paper.pdf) answers [maddison1997.2](../../../questions/maddison1997.2.json) by summing the probabilities of hidden histories on every candidate rooted binary species tree. A family can experience an ancestral duplication with differential retention, within-copy coalescence and repeated terminal replacements. Each species contributes one sampled gene per family. Inference assumes independent families with known numbers of transfer opportunities.

## Run the example

Use Python 3.11 or later. In the [example](checks/example.json) each panel gives a nonnegative integer exposure and a list of gene trees. A taxon is a string and a fork a pair of subtrees. Each tree must contain the same labels, each exactly once. The parameter grid gives prior weights and triples of duplication probability, edge escape probability and transfer probability per opportunity. Supply fractions as strings for exact rational values.

```sh
python3 -B checks/mixed.py checks/example.json
python3 -B checks/verify.py
```

The [program](checks/mixed.py) returns the joint modes, posterior probabilities for topologies and parameters, and conditional event summaries for each distinct observation. The synthetic data give posterior probability 0.970791 to the topology `((A,B),(C,D))`. The computation enumerates labelled trees and marked forests and can be expensive.

## Interpretation

A panel pair with known consecutive exposures identifies the species topology and transfer probability in the population. On at least four species the full laws identify all the parameters. With three species, duplication and delayed coalescence can remain confounded. The finite-grid calculation permits a single panel, for which the calibration theorem need not apply. The event summaries include hidden occurrences, including replacements overwritten by later events.

[Paper source](docs/paper.tex) · [Proof scope](docs/FORMALIZATION.md) · [Theorem map](docs/theorem-map.tsv) · [Replay](SUBMISSION.md)
