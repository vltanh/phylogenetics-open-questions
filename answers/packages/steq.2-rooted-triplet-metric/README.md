# A two-anchor rooted-triplet distance for STEQ

Work on [steq.2](../../../questions/steq.2.json).

This extension estimates a species tree from rooted gene-tree topologies with two passes over loci, quadratic pair counting and quadratic working memory. At population frequencies its dissimilarity is the exponential of minus the coalescent depth of each pair's species MRCA. This gives the exact rooted topology and internal coalescent lengths under the stated model. Positive triple coverage and topology-independent taxon deletion suffice for consistency.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source and scope audit](docs/RESEARCH.md)
- [Python estimator](src/triplet_metric.py) and [checks](checks/verify.py)
- [Lean draft](lean/README.md) and [standalone Palomar source](TripletMetric-source.tar.gz)

Run `python -B checks/verify.py` from this directory. The prototype accepts rooted trees as nested tuples of uniquely labelled leaves and a restartable iterator for the two passes. The checks use abstract synthetic examples. Four Lean proofs are unfinished and Lean compilation was deferred.
