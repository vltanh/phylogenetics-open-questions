# Population sizes can reverse the large-deviation ranking of species-tree methods

**Catalogue status: Partial.**

Question [`roch2012.5`](https://doi.org/10.1142/9789814447973_0029) asks to extend Roch's analytical comparison to larger taxon sets and varying population sizes. This directory covers **all positive internal/root population-size ratios on the original three-taxon, one-allele, perfectly observed genealogy model**. Larger taxon sets remain open.

## Result

Write `theta = N_root / N_internal` and `x = root_coalescence_rate * internal_time_length`. The exact error exponents of STEAC/SC and rooted-triple plurality (R*/STAR/MDC in this setting) satisfy, for every sufficiently large `x`:

| Population ratio | Larger exponent, hence faster exponential decay of error |
|---|---|
| `0 < theta < 2` | STEAC |
| `theta = 2` | STEAC |
| `theta > 2` | Rooted-triple plurality |

The equality case is proved with a finite witness, not inferred from a limiting slope. Explicit sufficient branch-length thresholds cover every positive ratio. The formulas also support a practical one-dimensional exact-rational interval evaluator.

The eventual ranking does not determine all finite lengths: at `theta = 201/100` and `x = 8`, STEAC wins, but the same ratio eventually favors plurality. This is a strict analytic certificate using rational tilts and rational bounds on exponentials.

The [paper](docs/paper.pdf) contains the model, exact MGF derivation, complete finite certificate proofs, prior-work distinctions, and the paper-to-Lean map. Its [LaTeX source](docs/paper.tex) is included.

## Proof and verification boundary

Every numbered **deterministic** theorem in the manuscript has a Lean proof using exactly the displayed MGF, its removable value, its infimum, and the known plurality coefficient. No optimizer, derivative sign, asymptotic expansion, or desired comparison is assumed in the phase proofs. Definitions import only Mathlib.

The manuscript derives the MSC conditioning and integral formulas and uses Cramér’s theorem to convert the coefficients to probabilistic error exponents. The Lean proofs begin with those coefficient formulas. The interval evaluator has independent numerical checks.

Lean, NanoDa and verified Con-Ron accepted all 11 original targets.

## Reproduce

```sh
python checks/verify.py
python checks/check_package.py
python checks/certified.py 3 4 --steps 48 --bits 256
```

`verify.py` uses `mpmath` and `sympy`; `check_package.py` uses `PyYAML` and `jsonschema`; `certified.py` uses only Python's standard library. The certificate evaluator uses exact fractions, directed dyadic rounding, Taylor remainder bounds and derivative bracketing. It reports an explicit error if the requested precision cannot certify a sign; increase `--bits` in that case.

The independent mathematical checks cover 84 MGF/derivative interval pairs, 24 direct integrals of the conditional genealogy law, 18 minimizer enclosures, 17 phase settings, four exact boundary-polynomial inequalities and 11 exact checks of the finite reversal witness. These finite checks support the implementation; the unbounded phase theorem follows from the mathematical proofs.

From `lean/`, run `lake exe cache get` to obtain the pinned Mathlib cache and `lake build` to compile the project.

Lean and Mathlib are pinned to `v4.37.0-rc1`, with the exact dependency manifest. Compile the manuscript with a standard LaTeX distribution:

```sh
cd docs
pdflatex paper.tex
pdflatex paper.tex
```

## Main correspondence

| Manuscript | Lean source | Main declarations |
|---|---|---|
| Theorem 1.1, eventual phase | `lean/PopulationPhase/Boundary.lean` | `eventual_population_phase` |
| Lemma 2.1, plurality coefficient bounds | `lean/PopulationPhase/Algebra.lean` | `plurality_bounds`, `plurality_boundary_lower` |
| Theorem 2.2, ratio below two | `lean/PopulationPhase/Phase.lean` | `low_rate_certificate`, `low_rate_phase` |
| Theorem 2.3, ratio above two | `lean/PopulationPhase/Phase.lean` | `high_rate_certificate`, `high_rate_phase` |
| Theorem 2.4, ratio exactly two | `lean/PopulationPhase/Boundary.lean` | `boundary_certificate`, `boundary_phase` |
| Theorem 3.1, interior winning point and later reversal | `lean/PopulationPhase/Witness.lean` | `interior_winning_witness`, `fixed_population_ranking_reversal` |

## Package

- `docs/`: draft paper and source.
- `lean/PopulationPhase/`: canonical definitions and proofs.
- `lean/palomar/PopulationPhase/`: 11 independent Challenge/Solution targets, Comparator configuration, official v0.4 metadata.
- `checks/`: mathematical checks, exact-rational evaluator, package validation and deterministic packaging.
- `submission.zip`: self-contained project source archive; the project path inside it is `roch2012.5-population-size-phase/lean`.
- `MANIFEST.sha256` and `submission.sha256`: source and archive hashes.

## Remaining work

The larger-taxon comparison, time-varying population sizes, gene-estimation error, multiple alleles and unequal-population maximum-likelihood ranking remain open in this work. The exponents describe asymptotic decay as the number of independent loci increases at a fixed species tree.

The-Anh Vu-Le directed the project. OpenAI Codex prepared the proof, source drafts, implementation and manuscript; a separate parent agent reviewed the mathematics and Lean sources. No independent human review or source-author endorsement is claimed. Apache-2.0, following the repository license.
