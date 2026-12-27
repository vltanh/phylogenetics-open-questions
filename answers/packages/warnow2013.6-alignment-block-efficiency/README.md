# Aligned sites and matched composition blocks in a Jukes–Cantor quartet

[Warnow’s question](../../../questions/warnow2013.6.json) asks when more sequence data can offset the loss of alignment information. The [paper](docs/paper.pdf) gives a partial answer for two stationary JC69 quartet hypotheses with known edge parameters. Blocks correspond across taxa, and each reports only per-taxon nucleotide counts.

Near the star, the optimal limiting accuracy crosses at 171 matched blocks per 208 aligned sites for **any block length tending to infinity**. A quadratic score on counts attains this limit. At length two the optimal crossover lies between 0.84248 and 0.84249 blocks per aligned site, and the quadratic score falls short. At fixed separation, a finite alignment can beat every sufficiently long global composition profile. The results leave empirical comparisons with estimated alignments and unknown block boundaries open.

[TeX](docs/paper.tex) · [Prior work](docs/SOURCES.md) · [Proof map](docs/FORMALIZATION.md) · [Lean targets](lean/palomar/BlockInformation/Challenge.lean) · [Alignment](lean/palomar/BlockInformation/formalization.yaml)

## Reproduction

From the package directory run

```sh
sha256sum -c MANIFEST.sha256
python3 checks/package.py
python3 checks/verify.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
python3 checks/comparator.py
```

The [archive](palomar-alignment-block-information.tar.gz) contains the standalone Lean project. The package check compares its members byte for byte with the local source. To replay an extracted build, run `lake build` in the extraction directory and pass that directory to `checks/comparator.py`. The script runs the axiom audit, exports the Challenge and Solution and checks them with Comparator, Lean, NanoDa and verified con-ron. Only the separate Challenge has statement placeholders. The library and Solution may depend on `propext`, `Quot.sound` and `Classical.choice`.
