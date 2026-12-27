# Selective and simultaneous quartet tests for a data-dependent guide tree

A guide tree chosen by maximum quartet support can favor samples that reject a true null. [ECToBlob's selection question](../../../questions/ectoblob.7.json) asks how to test edges when guide choice and testing reuse the loci. The finite method conditions on any specified event, including a particular edge appearing in the guide. It covers star and T1 quartet probabilities and allows arbitrary dependence among quartets at a locus. Each locus must satisfy the target null independently, with conditional probabilities understood given usability.

* [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
* [Reference implementation](selective_quartets.py), [exact checks and simulations](checks/verify.py), [recorded results](checks/results.json)
* [Lean project](lean/README.md), [proof map](docs/FORMALIZATION.md) and [Comparator configuration](lean/palomar/SelectiveQuartets/comparator.json)
* [Standalone archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

For a species tree with cherry `04` and a multifurcation, the target `0123` has a star distribution. With four loci and branch length $\log 5$ in coalescent units the usual 5% dispersion test rejects with probability $1/27$ overall and $1059/13163$ given that the guide contains cherry `01`. The [coalescent example](checks/verify.py) uses the full guide search with lexicographic tie priority.

## Choosing a procedure

For a finite alphabet of full records, `component_tail` accepts a deterministic selection event and a statistic. Supply the whole design alphabet partitioned by target split, with the specified major split first. The product of compatible rows gives a restricted reference distribution without estimating unknown probabilities of full gene trees. The maximum over those products can be conservative and takes exponential time. For example, let the record be the split itself and retain samples in which it is the first split that wins the local count comparison.

```python
from selective_quartets import component_tail, likelihood_ratio, winner

def counts(word):
    return tuple(word.count(i) for i in range(3))

p = component_tail((0,)*6, ((0,), (1,), (2,)),
                   lambda w: winner(counts(w)) == 0,
                   lambda w: likelihood_ratio(counts(w), star=True),
                   star=True)
assert 0 < p < 1
```

For larger records, the selection callback must rerun the whole specified search on each word. The [edge example](checks/verify.py) in `component_calibration` uses five-taxon trees as records. Conditioning on a particular output of a randomized routine can be done with fixed independent seeds.

A fixed scored family admits a cheaper replacement bound with `--replacement`. The result includes a safe number of locus changes, and upper bounds on the selective tails using contrasts and likelihood ratios. Small score margins can give a bound of one. The Gaussian pivots use a whole-locus covariance estimate and need a fixed family with the nondegeneracy and limiting selection assumptions of the paper. The simultaneous option controls the unconditional probability of any false rejection across a fixed universe under arbitrary selection. These alternatives use the null and ordering specified for each test. Taking the smallest reported value without multiplicity correction can invalidate calibration.

## Reproduction

Use Python 3.11 or later with the standard library.

```sh
python3 -B selective_quartets.py examples/local-counts.json
python3 -B selective_quartets.py examples/guide-selection.json --replacement
python3 -B checks/verify.py
cd lean
lake build
lake env lean scripts/Audit.lean
```

For the [local example](examples/local-counts.json), give counts in the priority order of splits. The exact local calculation assumes iid usable loci. For the [guide example](examples/guide-selection.json), supply fixed candidate guides in tie priority order and a zero-based target quartet index. A history gives a positive integer multiplicity and split labels in the same quartet order as the guides. Use `0`, `1`, `2` for the resolved topologies and `null` for missing or unresolved observations. Ineligible target records contribute to guide scores through their other labels and are held fixed for the finite conditional bound. The scored list determines the universe used by the simultaneous correction.

The examples illustrate statistical effects under quartet nulls. Inferring a network cut edge from such a null requires model assumptions. The manuscript separates false rejection control from the behavior of the full ECToBlob contraction sequence.
