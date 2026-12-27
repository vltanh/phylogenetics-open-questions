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
OPENBLAS_NUM_THREADS=1 python checks/check_monophyly.py
```

The [implementation](checks/concordance.py) exposes `solve`. Supply an integer array of sample counts with one row per deme and one column per species, a rule, a list of finite epochs `(duration, rates, boundary)`, and rates for the final epoch. `first_inter_species_rule()` returns the probabilities of each first pair at a specified checkpoint and eventually. Choose the boundary at the oldest species split with `observe_after`, counting completed finite epochs from zero, to obtain Takahata-concordance. If the split lies inside a finite epoch, subdivide the epoch there with the identity boundary. The default checkpoint is the start of the terminal epoch. `monophyletic_rule(((0, 1), 2), 3)` selects the indicated target tree, using sample indices from zero. Its eventual success mass is monophyletic concordance.

The checks compare closed-form and recursive panmictic calculations, a labeled-history oracle under asymmetric migration, and independent destinations for stochastic reassignment. The monophyly check enumerates complete labeled histories and tests clade membership directly. [Recorded baseline checks](checks/results.json)

The Lean library proves migration and coalescence count identities, boundary invariance, generator projection, a clade obstruction, and the occupancy count. The complete monophyly path criterion, epoch probability formulas, and uniformization error appear in the manuscript. [Lean claim map](docs/CLAIM_MAP.md)
