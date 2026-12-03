# Sharp reconstruction guarantees from incomplete tree distances

A partial answer to warnow2017.2. The missing pairs must form a
matching to identify the topology of every positively weighted binary
tree on a fixed observation mask. With a nonempty matching of missing
pairs, the sharp uniform error threshold is one quarter of the shortest
internal edge.

A sparse alternative observes all distances to one reference taxon and
one crossing pair for each internal clade. It recovers topology after
sorting similarities when absolute errors are less than one third of
the shortest internal edge. The threshold is sharp even for a seven-pair
mask that covers both competing trees. Exact data recover edge lengths
using as few as 2n−3 observed pairs.

The [TeX](docs/paper.tex) and [PDF](docs/paper.pdf) give the proofs and
finite-sample bounds. The [reference implementation](checks/reconstruct.py)
and [experiments](docs/EXPERIMENTS.md) test two simulated locus-coverage
patterns. Arbitrary noisy masks and pooled internode distances remain
outside these guarantees.

The [standalone Palomar archive](submission.zip) includes pinned
dependencies, the manuscript, the code and eight draft Lean targets.
Eight library proofs remain unfinished and Lean and Comparator were
deferred. See [proof inventory](docs/REPORT.md) and [credits](docs/CREDITS.md).
