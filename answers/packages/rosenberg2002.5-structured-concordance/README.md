# Concordance probabilities with migration and multiple samples per species

This draft addresses `rosenberg2002.5`. It computes the three collapsed topology probabilities, Takahata-concordance, and monophyletic concordance for arbitrary finite three-species samples under a finite-epoch structured coalescent. It also computes monophyletic concordance with any rooted binary species tree. Lineage counts preserve the probabilities of the target events. Their state space is polynomial in within-species sample sizes when the numbers of demes and species are fixed.

Each epoch specifies same-deme pair coalescence rates and backward migration rates. Between epochs, lineages are independently reassigned by a supplied matrix. The terminal epoch must allow eventual coalescence. The solver evaluates matrix exponentials and absorption probabilities numerically. Concordance from a nonmonophyletic collapsed tree with more than three species remains outside the result.

- [Draft paper (PDF)](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source and prior-work audit](docs/SOURCES.md) and [Lean claim map](docs/CLAIM_MAP.md)
- [Standalone Palomar source](submission/palomar-source.zip) and [SHA-256](submission/palomar-source.zip.sha256)

Run the reference checks with the pinned Python dependencies.

```sh
python -m pip install -r requirements.txt
OPENBLAS_NUM_THREADS=1 python checks/verify.py
```

The [implementation](checks/concordance.py) exposes `solve`. Supply an integer array of sample counts with one row per deme and one column per species, a rule, a list of finite epochs `(duration, rates, boundary)`, and rates for the final epoch. `first_inter_species_rule()` returns the three first-pair probabilities, both at the final epoch boundary and eventually. End the last finite epoch at the oldest split to read Takahata-concordance. `monophyletic_rule(((0, 1), 2), 3)` computes success and failure for the indicated target tree, also before and after the last boundary. Both functions use sample indices starting at zero.

The checks reproduce closed-form and recursive panmictic calculations, compare with an independent labeled-history calculation under asymmetric migration, test random boundary assignment, and run a 15-copy example. [Recorded results](checks/results.json)

Six proof bodies in the [draft Lean library](lean/StructuredConcordance/Core.lean) are unfinished. Challenge has seven placeholders and the Solution delegates to the library. Lean, Comparator, and NanoDa checks were deferred.

The-Anh Vu-Le directed the research. OpenAI Codex reviewed the sources and drafted the mathematical argument, implementation, and formal statements.
