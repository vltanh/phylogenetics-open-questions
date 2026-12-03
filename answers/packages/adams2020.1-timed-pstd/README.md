# Probabilistic species-tree distances on timed gene genealogies

For dated species trees and independent-lineage pulse networks, the draft defines Hellinger, directed KL, and Jensen–Shannon comparisons on the joint law of rooted gene-tree topology and its coalescence times. The two species models use the same sampled-copy labels and common time units. Multiple copies may start in one population.

The manuscript gives a forward density calculation, a finite test for infinite directed KL, a tail bound for numerical integration, and bounded Monte Carlo estimators of squared Hellinger and Jensen–Shannon. A two-species example has zero topology-based distance and positive timed Hellinger distance, with infinite KL in one direction.

## Sources

- Adams and Castoe define topology-based pSTD in Eqs. (1)–(4) and ask for the timed extension on p. 204. [Original question](https://doi.org/10.1093/sysbio/syz031)
- The coalescent survival and event factors use established genealogy likelihoods for species trees and networks. [Rannala and Yang, Eqs. (7)–(9)](https://doi.org/10.1093/genetics/164.4.1645) · [Yu et al., Materials and Methods](https://doi.org/10.1073/pnas.1407950111) · [Wen et al., Eq. (1) and S1 Text](https://doi.org/10.1371/journal.pgen.1006006)
- The earlier catalogue discussion of multisample topology probabilities covers a different marginal of the same genealogy. [PR #1314](https://github.com/vltanh/phylogenetics-open-questions/pull/1314)

## Files and checks

- [TeX](docs/paper.tex) and [PDF](docs/paper.pdf).
- [Python implementation](checks/timed.py) evaluates ranked genealogy densities and simulates from them in the finite epoch model. The bounded Monte Carlo estimator is executable. The cell-based KL support decision and certified integration are specified in the paper.
- `python3 checks/verify.py` runs 796 analytic density and support comparisons, evaluates 100 simulated pulse histories, and compares both estimated distances with the exact two-species values using 20,000 simulated genealogies.
- [Lean definitions](lean/TimedPstd/Model.lean) and [six draft targets](lean/TimedPstd/Results.lean) record the forward density, its normalization and support, KL and the time tail, the estimator identities, and the shifted-exponential comparison. Six proof bodies are unfinished. The paper gives the finite integration and sampling-error proofs.
- [Pinned standalone Palomar archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS). The source pins Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Lean compilation and Comparator are deferred.

Richard H. Adams and Todd A. Castoe posed the extension. The-Anh Vu-Le directed the investigation. OpenAI Codex derived the support and approximation results and prepared the manuscript, implementation, and Lean draft.
