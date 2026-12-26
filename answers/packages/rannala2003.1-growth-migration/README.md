# Bayesian multilocus coalescence with within-branch growth and migration

The model uses a supplied rooted binary species topology, exponential population sizes within nonroot branches, and continuous migration between coexisting populations. The sampler retains migration and coalescence histories at independent loci and jointly updates divergence times, growth slopes, inverse sizes and migration rates.

The history simulator uses explicit inverse clocks. Given the histories, Gamma full conditionals update inverse sizes and migration rates. A whole-prior refresh gives a posterior total-variation bound that depends on the data.

[Manuscript (PDF)](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources](docs/SOURCES.md) · [Lean scope](docs/CLAIM_MAP.md) · [Standalone archive](submission/palomar-source.zip) · [SHA-256](submission/palomar-source.zip.sha256)

Run `python3 checks/verify.py` for the synthetic history-density, rate-update, clock and posterior checks.
