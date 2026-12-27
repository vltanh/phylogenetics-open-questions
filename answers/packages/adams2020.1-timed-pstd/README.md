# Probabilistic species-tree distances on timed gene genealogies

For dated species trees and independent-lineage pulse networks, the draft defines Hellinger, directed KL, and Jensen–Shannon comparisons on the joint law of rooted gene-tree topology and coalescence times. The two species models use the same sampled-copy labels and common time units. Multiple copies may start in one population.

The manuscript gives a forward density calculation, a finite criterion for infinite directed KL, a tail bound for certified integration, and bounded Monte Carlo estimators of squared Hellinger and Jensen–Shannon divergence. A two-species example has zero topology-based distance and positive timed Hellinger distance, with infinite KL in one direction.

## Sources

- Adams and Castoe define topology-based pSTD in Eqs. (1)–(4) and ask for the timed extension on p. 204. [Original question](https://doi.org/10.1093/sysbio/syz031)
- The survival and event factors come from genealogy likelihoods for species trees and networks. [Rannala and Yang, Eqs. (7)–(9)](https://doi.org/10.1093/genetics/164.4.1645) · [Yu et al., Eqs. (4)–(5)](https://doi.org/10.1073/pnas.1407950111) · [Wen et al., Eq. (1) and S1 Text §1.3](https://doi.org/10.1371/journal.pgen.1006006)

## Files and checks

- The [manuscript](docs/paper.pdf) gives the density derivation, the exact support criterion, certified integration and the Monte Carlo concentration bound. [TeX source](docs/paper.tex)
- The [Python implementation](checks/timed.py) evaluates ranked genealogy densities and samples genealogies in the finite epoch model. The evaluator and sampler use normalized pulse rows and floating-point event times. They report overflow in rate or log-density arithmetic and sampled times that round to a previous event or boundary.
- Run `python3 checks/verify.py` for analytic densities, support checks, and seeded sampling. Run `python3 checks/verify_independent.py` for an independent Decimal enumeration of unaggregated histories and numerical edge cases.
- The [Lean model](lean/TimedPstd/Model.lean) and [registered proofs](lean/palomar/TimedPstd/Solution.lean) cover open-cell support, KL singularity on a positive-measure set, bounded mixture scores and their expectations for normalized nonnegative measurable densities, and the exact shifted-exponential comparison. General density normalization, the two-model point-witness criterion, the tail bound, certified integration and Monte Carlo concentration are manuscript arguments.
- The [standalone source archive](submission/palomar-submission.tar.gz) pins Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. [Checksum](submission/SHA256SUMS) · [Comparator configuration](lean/palomar/TimedPstd/comparator.json)

Richard H. Adams and Todd A. Castoe posed the extension. The-Anh Vu-Le directed the investigation.
