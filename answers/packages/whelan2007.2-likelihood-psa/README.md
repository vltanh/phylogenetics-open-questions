# Likelihood-proportional partial stepwise addition with full support

This research draft addresses `whelan2007.2`. It gives a sampler for unrooted binary topologies on a fixed leaf set with stationary probability proportional to a deterministic positive topology likelihood. It preserves fit-weighted plucking and random reinsertion order. A fixed-triple global component gives positive one-step probability for every topology and a finite-time bound on the sampling law.

The [manuscript](docs/paper.pdf) proves the ordered insertion history, exact acceptance correction, global mixing bound and continuation-score certificate. It also gives an independent exact sampler when the weights depend on a fixed taxon core. The [source audit](SOURCE_AUDIT.md) compares the original request with published search and sampling methods.

Run the executable checks with Python 3.10 or later.

```sh
python -B checks/verify.py
python -B checks/verify_independent.py
```

The implementation works on topologies with nonnegative integer tip labels and exact positive rational score callbacks. The checks use synthetic two-state site patterns, enumerate small topologies and verify the fixed-core law. An independent child-partition census checks topology restriction by split intersection and replays the sampler’s choices to recover exact transition probabilities. A deterministic numerical optimizer supplies the weights of the sampled law. Large-instance performance and Leaphy integration are outside the package scope.

## Lean and Palomar

Lean verifies finite auxiliary-choice detailed balance and stationarity, the global restart minorization and total variation bound, the continuation identity and envelope, the exact rejection law, and the equal-fiber core law. The ordered-history count assumes the topology-to-history equivalence. The definition `PSASampling.graphInsertionStatement` states the graph-level insertion inverse. The manuscript establishes that inverse, the topology correspondence and the likelihood interpretation for missing taxa.

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

The [standalone Palomar source archive](submission/palomar-submission.tar.gz) includes the sources, pins, proof targets and executable checks. [SHA256SUMS](submission/SHA256SUMS) identifies the archive. To regenerate the archive, run `python checks/sync_palomar.py` followed by `python checks/package_submission.py`.
