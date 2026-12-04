# Likelihood-proportional partial stepwise addition with full support

This research draft addresses `whelan2007.2`. It gives a sampler for unrooted binary topologies on a fixed leaf set with stationary probability proportional to a deterministic positive topology likelihood. It preserves fit-weighted plucking and random reinsertion order. A fixed-triple global component gives positive one-step probability for every topology and a finite-time bound on the sampling law.

The [manuscript](docs/paper.pdf) proves the ordered insertion history, exact acceptance correction, global mixing bound and continuation-score certificate. It also gives an independent exact sampler when the weights depend on a fixed taxon core. The [source audit](SOURCE_AUDIT.md) compares the original request with published search and sampling methods.

Run the executable checks with Python 3.10 or later.

```sh
python checks/verify.py
```

The implementation works on topologies with nonnegative integer tip labels and exact positive rational score callbacks. The checks use synthetic two-state site patterns and enumerate all topologies through seven taxa. A separate demonstration checks the fixed-core law. Using numerically profiled likelihoods targets the resulting deterministic weights. No large-data performance or integration with Leaphy has been tested.

## Lean and Palomar

The draft uses Lean 4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All six theorem proofs are open placeholders. Lean and Comparator compilation were deferred. The topology lemma works with finite labelled graph representatives. It states the one-step inverse and complete edge count underlying the paper's ordered completion induction. The probability targets work on finite states with the resulting ordered proposals. The finite quotient, general Markov-model core interpretation and executable sampler are in the manuscript and implementation rather than formalized as Lean algorithms.

The [standalone Palomar source archive](submission/palomar-submission.tar.gz) includes the sources, pins, proof targets and executable checks. [SHA256SUMS](submission/SHA256SUMS) identifies the archive. To regenerate the archive, run `python checks/sync_palomar.py` followed by `python checks/package_submission.py`.

Simon Whelan posed the question and introduced PSA. The-Anh Vu-Le directed the catalogue work. OpenAI Codex developed the mathematical argument, checks, manuscript and draft Lean. The contribution is unreviewed.
