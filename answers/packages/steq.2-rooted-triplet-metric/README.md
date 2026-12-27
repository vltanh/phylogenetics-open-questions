# A two-anchor rooted-triplet distance for STEQ

The population distance between taxa is the exponential of minus the coalescent depth of their species MRCA. Two anchors on opposite sides of the root suffice. The distances recover the rooted topology and the internal coalescent lengths. The estimator reads rooted gene trees twice and keeps a quadratic number of counters.

[Manuscript](docs/paper.pdf) · [Review and Lean coverage](docs/REPORT.md) · [Python estimator](src/triplet_metric.py)

The estimator accepts rooted trees as nested tuples of uniquely labelled leaves and a restartable iterator for the two passes. Each gene tree's labels must be among the declared taxa. Missing taxa and unresolved input triplets are handled in the counts. The consistency theorem assumes the MSC on independent loci with positive triple coverage and deletion independent of the gene-tree topology.

```sh
python3 -B checks/verify.py
cd lean
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

[Standalone source archive](palomar-source.zip) · [SHA-256](palomar-source.sha256)
