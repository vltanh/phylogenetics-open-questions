# Population-size calibration of sequence dissimilarity

Partial, model-qualified progress on **heled2012.2**. For independent branch sizes drawn from any positive finite law in a two-species coalescent with an independent exponential split age, the package gives:

- an exact linear-arithmetic-time calculation of within- and between-species average sequence dissimilarity;
- a sum-of-squares characterization: one constant size matches both sampling schemes exactly **if and only if the branch-size law is constant**;
- strict decrease of the between-species calibrated size with mutation scale;
- an exact two-point geometric-mean crossover and fixed-scale families with arbitrarily large multiplicative error in either direction.

Heled’s Section 2.2 reports simulations with independent branch draws and suggests the geometric mean as an approximation to their fitted constant size. The proofs below concern a two-species model with an independent exponential split age and characterize exact calibration and fixed-rate ratio bounds. The original simulation settings and general all-taxon calibration remain open.

## Paper and Lean formalization

- [Paper PDF](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Definitions](lean/PopulationCalibration/Defs.lean) and [source proofs](lean/PopulationCalibration/Main.lean).
- [Theorem correspondence and verification limits](docs/verification.md).
- [Palomar Challenge](lean/palomar/PopulationCalibration/Challenge.lean), [Solution](lean/palomar/PopulationCalibration/Solution.lean), [Comparator configuration](lean/palomar/PopulationCalibration/comparator.json), and [formalization metadata](lean/palomar/PopulationCalibration/formalization.yaml).
- [Submission archive](submission.zip), [archive checksum](submission.zip.sha256), and [file manifest](submission-manifest.json).

**Lean status:** AI reviewed and Lean verified. Lean, NanoDa, and verified con-ron accepted all 21 original theorem targets. The enforcing axiom audit checked the proof library and Solution. The formal statements concern the explicit integrated finite kernels. The stochastic construction, exponential integration, and Jukes–Cantor interpretation supply their mathematical context.

The toolchain and dependency revisions are pinned to the reference project's Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

The submission project path is `lean/` relative to this directory or the extracted archive. The Comparator configuration is `palomar/PopulationCalibration/comparator.json`, relative to that project path. Use the pinned toolchain and Comparator to reproduce local verification.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PopulationCalibration/comparator.json
cd ..
```

## Reproduce the arithmetic and source checks

From this directory, using Python 3 with only its standard library:

```sh
python checks/verify.py
python lean/scripts/sync_challenge_defs.py
python checks/package.py --check
```

The arithmetic checker tests 372 positive finite laws, 3,348 kernel cases, 1,116 rate comparisons, 100 growing-family cases, 36 geometric crossovers, and seven explicit bound witnesses with exact rational arithmetic. It separately averages the terminal/root pair kernel, then compares that value with the fast formula and the positive-square identity. These are finite checks supporting the mathematical source audit, not a replacement for universal proofs. The recorded results are in [verification.json](checks/verification.json).

To calculate exact quantities for a supplied finite law:

```sh
python checks/verify.py --law '[["1/2","1"],["1/2","4"]]' --s 1 --r 2
```

Here each pair is `[probability, population_size]`, `s = 8 μ / 3` is the JC Laplace scale, and `r` is the exponential split-age rate. In the inspected Heled Yule convention with two extant species, `r = 2 λ`. The example returns between-species calibrated size `13/7`, within-species calibrated size `667/373`, within-species ASD `2001/4160`, and between-species ASD `23/40`.

To rebuild the paper with a local TeX installation:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=docs docs/paper.tex
```

To regenerate only the independent statement wrappers and reproducible archive:

```sh
python lean/scripts/sync_challenge_defs.py --sync
python checks/package.py
```

## Provenance

This directory follows `fischer2025-perfect.3-fixing-taxon-extremum`. An OpenAI Codex research agent developed the proofs, paper, code, and package; other agents independently checked the algebra and model scope. No human line-by-line review or specialist novelty certification is claimed. The prior-directory audit excluded the already worked `heled2012.1`; the proposed fallback `mehta2016.2` was rejected because its general case was solved in published work in 2022. The present question directory was absent from the inspected prior-PR index.

Apache-2.0; see [LICENSE](LICENSE).
