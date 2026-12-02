# Bayesian multilocus coalescence with within-branch growth and migration

This draft addresses `rannala2003.1`. It combines exponential changes in population size with continuous migration on a supplied rooted binary species topology. The model uses independent loci, multiple sampled lineages per species, unknown ordered divergence times, and a fixed sequence clock. The final ancestral population has a positive constant coalescence rate.

The sampler uses explicit coalescent and migration histories. Given those histories, it samples inverse-size and migration scales from Gamma full conditionals. It updates divergence times and growth as well. A joint-prior refresh ensures a uniform minorization under the stated likelihood and normalization assumptions. Its bound is data dependent, and efficiency on long alignments remains unmeasured.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Prior-work audit](docs/SOURCES.md) and [Lean claim map](docs/CLAIM_MAP.md)
- [Standalone Palomar source](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.zip.sha256)

Run `python3 checks/verify.py` from this directory. The reference code uses the Python standard library. It checks competing hazards, a hand-calculated history density and full conditional, and a synthetic posterior against independent rejection sampling. It also exercises a two-locus chain and an alternative four-species topology. [Recorded results](checks/results.json)

Use `Tree(number_of_species, children, bands)` in [the reference implementation](checks/coalescent.py). Number extant populations first and internal nodes in postorder. Each band is a directed pair of population IDs, interpreted backwards in time. `prior_state(tree, samples, data, rng)` constructs a valid starting state, with one array of species labels and one array of site columns per locus. Site states are integers from zero to three. `iterate` advances the state and retains histories and per-locus log likelihoods. The reference priors are independent bounded uniform gap and growth priors and independent Gamma rate priors, given in the source. Extract the current node times with `tree.ages(parameters.gaps)`.

Six library proof bodies in [the Lean draft](lean/GrowthMigration/Core.lean) are unfinished. Palomar Challenge has seven placeholders and Solution delegates to the library. Lean, Comparator and NanoDa were deferred.

The-Anh Vu-Le directed the research. OpenAI Codex reviewed the sources and drafted the mathematics and the artifacts.
