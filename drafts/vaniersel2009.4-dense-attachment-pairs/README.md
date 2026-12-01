# Faster level-two reconstruction from dense triplets

This package answers `vaniersel2009.4`. The implementation constructs a reduced rooted binary level-two network displaying every positive observation in O(n⁵) word operations. The manuscript also improves explicit enumeration of simple fixed-level networks, the question in `habib2012.2`.

[Four-page manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Source and application data](docs/CREDITS.md) · [Checks](docs/REPORT.md)

```shell
python3 checks/verify.py
python3 checks/example.py --graphs path/to/triplets.txt
```

The three-column input uses one rooted triplet per line, with the outgroup last. It must contain at least one observation on each three-element taxon set. The example command returns each witness as a labelled arc list and checks its full switching profile. Its extra minimum-level checks try the two lower caps. Full graph switching in this independent output check can be exponential in the total number of reticulations.

`reconstruct(taxa, observations, level=2)` accepts explicit taxa, including singleton and two-leaf cases. It returns a graph or `None`, followed by search counts. `failures(scaffold, taxon, requests)` returns the signed loss for every pair of parent arcs for a new taxon on any fixed-rank scaffold.

The [draft Lean package](lean/palomar/AttachmentPairs/formalization.yaml) has four explicit unfinished proofs. Lean compilation is deferred.
