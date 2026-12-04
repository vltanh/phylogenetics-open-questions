# Four-point signal, noise and quartet recovery

Under the strict-clock multispecies coalescent and Jukes–Cantor model, the two raw Hamming gaps determine the unrooted quartet decision. The draft gives their signal-to-noise ratio, low- and high-rate limits, finite error bounds, and a bivariate Gaussian limit near a polytomy. Its exact finite-sample algorithm integrates the genealogy shared across sites at each locus before combining loci.

The [paper](docs/paper.pdf) defines the rule and its two tie conventions. Run `python -B checks/verify.py` for rational star calculations and numerical checks on balanced and comb species trees. Lean and Comparator execution are deferred.
