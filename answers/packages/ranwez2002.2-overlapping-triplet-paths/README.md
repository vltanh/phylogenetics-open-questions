# Estimating a long phylogenetic path with overlapping triplets

This draft addresses catalogue question `ranwez2002.2`. For ordered intermediaries attached along a focal path in the two-state symmetric model, it fits consecutive triplets by maximum likelihood and combines their short distances by an exact path identity. With bounded local lengths and a fixed absolute error tolerance, a linearithmic number of sites in the number of helpers suffices at fixed confidence. A fixed sparse panel can require exponentially many sites because it leaves a long gap without an observed attachment.

The reference implementation takes the helper order as input and abstains when a local likelihood fit falls outside the positive-length case. For a generated 41-tip alignment, it estimates a focal length of 20.6 as about 20.45 even though the endpoint correlation is about one billionth. Choosing intermediaries from an unknown tree, extending beyond CFN, and using fitted subtree likelihoods during agglomeration remain open.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Prior-work audit](docs/SOURCES.md) and [Lean claim map](docs/CLAIM_MAP.md)
- [Standalone Palomar source](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.zip.sha256)

Install the pinned Python dependency and run the deterministic verification from this directory.

```sh
python -m pip install -r requirements.txt
OPENBLAS_NUM_THREADS=1 python checks/verify.py
```

[Recorded results](checks/results.json) include exact rational telescoping checks, empirical relative-sign likelihood checks, and a numerical enumeration of one-site divergence for each fixed subset of up to two helpers on a small path.

The [draft Lean library](lean/PathTriplet/Core.lean) has six unfinished proof bodies, and Palomar Challenge has seven placeholders. Solution delegates to the library. Lean, Comparator and NanoDa checks were deferred.

The-Anh Vu-Le directed the research. OpenAI Codex searched the sources and drafted the mathematics, code, and package.
