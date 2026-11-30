# Gamma variation and identifiability for NSB TK4

**Question:** `balaban2022.2` — incorporating a measure of site-rate variation into the TK4 distance formula.

**Status: Claimed.** The known-law correction is already in the literature. The stronger result here identifies an unknown finite Gamma shape from one pair in the unequal-composition, positive-decay TK4 regime and gives exact ambiguity families outside that regime.

## Main findings

- The four ideal NSB replacement mismatch probabilities, together with the A+T frequency `omega`, recover the entire reversible strand-symmetric joint distribution. They preserve the information needed for the classical spectral correction.
- For known Gamma shape `alpha`, invert each nontrivial eigenvalue using `alpha * (lambda**(-1/alpha) - 1)` and apply the explicit TK4 distance formula. **This correction is prior art:** Gu–Li (1996) and Waddell–Steel (1997) provide general reversible rate-variable distances.
- For unknown shape, the common complementary-rate constraint gives one scalar equation. Its ratio is strictly increasing over the entire admissible interval, so there is at most one finite shape when `0 < omega < 1`, `omega != 1/2`, the even decay is positive, and the two odd decays are positive and distinct. The three substitution rates are unknown; the theorem uses one pair. It does not require three distinct nonzero decays.
- Balanced JC data can have shapes `1` and `2` with distances `9/4` and `3/2` and exactly the same joint distribution. The four mismatches are all `15/32`. The general JC ambiguity is classical; this is an explicit NSB witness.
- An unequal-composition reducible boundary also has a continuum of fitting shapes. Positive odd decay is essential. The scalar fitting equation defines a necessary superset of physical generators, so the implementation checks all inverse rates and full forward agreement.

The [paper](docs/paper.pdf), [source audit](SOURCES.md), and [proof map](PROOF_MAP.md) give the hypotheses and prior-art distinctions. The question's known-shape part is answered by the cited literature; the source-specific unknown-shape characterization is the claimed contribution.

## Run the numerical method

Python 3.10+; the executable uses the standard library. Inputs are **population mismatch probabilities after AC, AG, AT, CG replacement**, not raw k-mer Jaccards.

```sh
# The exact balanced witness, with either specified shape:
python3 src/tk4_gamma.py --omega 0.5 --mismatch 0.46875 0.46875 0.46875 0.46875 --alpha 1
python3 src/tk4_gamma.py --omega 0.5 --mismatch 0.46875 0.46875 0.46875 0.46875 --alpha 2

# Generate an unequal-composition example and infer its unknown shape:
python3 - <<'PY'
import sys
sys.path.insert(0, 'src')
from tk4_gamma import forward_summary, reconstruct, fit_unknown_shape
summaries = forward_summary(0.3, 0.12, 0.27, 0.19, 0.8)
print(summaries)
print(fit_unknown_shape(reconstruct(0.3, summaries)))
PY
```

The output includes recovered scaled rates, distance, eigenvalues, residuals and an ordinary floating-point bisection bracket. It is **not** an outward-rounded certificate or a statistical confidence interval. Incompatible data are rejected. Near balanced composition, population identifiability need not give stable inference.

## Verification

```sh
# NumPy, PyYAML and jsonschema are only validation dependencies.
python3 -m pip install -r checks/requirements.txt
python3 checks/test_population.py
python3 lean/scripts/sync_targets.py
python3 checks/check_metadata.py
```

The checker independently constructs the physical 4×4 generator and enumerates replacement mismatches from all 16 joint states. All 155 roundtrips and seven rejection checks passed. Largest relative shape error was `3.93e-11`; distance error was `9.45e-12`. A positive pair-distribution matrix with a negative inverted cross rate is correctly rejected, even though the scalar equation has a solution.

The **43 Lean targets are source-reviewed and uncompiled**. The development contains no proof placeholders; the independent Challenge deliberately contains the 43 posed statements with placeholders. A text checker verifies copied definitions, identical target signatures and explicit wrappers to the canonical proofs. It does not establish elaboration or kernel acceptance. Actual axiom inspection, Comparator and NanoDa remain pending.

The formal model starts from explicit population counts, block entries and the Gamma spectral observation formula. The standard Gamma-density integral and CTMC spectral decomposition are credited background. Python refinement, finite-genome error bounds, the upstream NSB Jaccard corrections and biological placement accuracy remain outside the formal boundary.

## Layout and submission

- `docs/paper.tex`, `docs/paper.pdf`: eight numbered mathematical results.
- `lean/RateVariation/`: definitions, algebra, entropy-secant proof, analytic monotonicity and main results.
- `lean/palomar/RateVariation/`: independent Challenge, Solution wrappers, Comparator and official v0.4 metadata.
- `lean/lake-manifest.json`, `lean/lean-toolchain`: exact Mathlib pin and Lean `v4.37.0-rc1`.
- `src/tk4_gamma.py`, `checks/`: executable, independent oracle, source checks and repository audit.
- [PALOMAR.md](PALOMAR.md): downstream verification and submission instructions.

The package follows `fischer2025-perfect.3-fixing-taxon-extremum`. The archive builder creates a deterministic source handoff with hashes; no external Palomar submission or acceptance is claimed.
