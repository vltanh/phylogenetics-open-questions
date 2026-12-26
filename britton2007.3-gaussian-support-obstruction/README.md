# Partial: exact CFN obstructions to the profile-to-marginal comparison

**Question:** `britton2007.3`, in *Statistical consistency and model misspecification*.
**Status:** **Partial**. This gives exact finite certificates and a quantitative obstruction to transferring comparison (B) from a Gaussian surrogate. The original general Gaussian-reparameterization and asymptotic questions remain open.

The draft paper is [docs/paper.pdf](docs/paper.pdf), with source [docs/paper.tex](docs/paper.tex). The directory follows the layout of `fischer2025-perfect.3-fixing-taxon-extremum`.

## Result

For a CFN quartet, fix four equal pendant fidelities, give the three topologies equal prior probability, and put the same uniform prior on internal fidelity `x` in `[0,1]`. This is a proper exponential branch-length prior under `x = exp(-2t)`.

A 50-site alignment contains all 16 binary patterns. At squared pendant fidelity `q = 1/5`, its frequencies equal the generating probabilities for split `12|34` with internal fidelity `x = 1/5`. All three profile maxima are interior, and profiles and integrated likelihoods have the same unique winning topology. Its supports are:

| Quantity | Exact value | Approximation |
| --- | --- | --- |
| Normalized profile support | `86812553324672 / 109689345779633` | 0.7914401595 |
| Posterior support | `109509891155668802086029 / 141408284919918224959117` | 0.7744234450 |
| Difference | Strictly greater than `17/1000` | 0.0170167146 |

Two further certificates strengthen the example:

1. **A continuum:** holding the observed alignment fixed, the same strict support reversal and same unique winning topology hold for every `q` in `[3/17,1)`. The proof uses a degree-18 polynomial with 19 positive exact Bernstein coefficients. The expected-frequency identity is asserted only at `q = x = 1/5`.
2. **A 2.5% obstruction:** a surrogate cannot preserve the relevant peaks and integrated masses each to relative error at most `1/40` while satisfying the opposite support order. Any coordinate-based application must preserve the integration measure, including the prior and Jacobian.

The model has known equal pendant lengths and binary states. The result does not establish an asymptotic failure of local Gaussian approximation, settle the model with all branch lengths unknown, or compare Bayesian support directly with bootstrap support.

## What was already known

Finite reversals were **already present numerically in Britton et al. (2007), Tables 1–2**. Svennblad et al. (2006) gave examples of likelihood and posterior topology differences; Kolaczkowski and Thornton (2007) studied how branch-length integration can increase or decrease support. This package claims an exact all-pattern witness, a certified continuum, and an explicit approximation barrier as a draft extension of those precedents. It does not claim the first observation of a finite reversal.

Repository search found no prior attempt on `britton2007.3`. PR [#178](https://github.com/vltanh/phylogenetics-open-questions/pull/178) treats `britton2007.2`, the bootstrap-to-profile comparison (A), with different results. The search and exclusions are recorded in [docs/selection-audit.json](docs/selection-audit.json) and [docs/LITERATURE.md](docs/LITERATURE.md).

## Verification and limits

The mathematical argument and the Lean source were reviewed by separate agents. Exact rational checks independently enumerate CFN ancestral states, verify all probabilities and the expected-frequency witness, calculate maxima and integrals, verify the 19-coefficient sign certificate, and check the 2.5% obstruction.

**Lean is a manually audited, uncompiled proof draft.** Lean's compiler, kernel, axiom-audit driver and Palomar comparator have not been run. The library and Solution contain no `sorry`, `admit`, custom axioms or unsafe declarations. The Challenge deliberately contains holes, as required for an independent Palomar statement environment. Passing the supplied source and arithmetic checks is not a claim of kernel verification.

Run the checks from this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The first script uses only the Python standard library. The second checks exact definition copies and all 36 Challenge/Solution signatures against the library, plus the proof-token source scan.

The pinned project uses Lean `v4.37.0-rc1` and mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, matching the reference layout. A reviewer can later run:

```sh
cd lean
lake build
lake env lean scripts/Audit.lean
```

## Paper and proof correspondence

| Paper result | Lean declarations in namespace `GaussianSupport` |
| --- | --- |
| CFN pattern probabilities and positivity | `cfn_bridge`, `family_cfn_bridge`, `family_probability_sum`, `family_probability_positive` |
| Full support and exact expected counts | `counts_positive`, `counts_sum`, `exact_expected_counts` |
| Peak bound and exact interior maxima | `weighted_peak_le`, `weighted_peak_lt`, `profile_maxima` |
| Exact integrated likelihoods | `evidence_exact`, backed by polynomial primitives and the fundamental theorem of calculus |
| Exact finite witness | `same_unique_best`, `profile_support_exact`, `posterior_support_exact`, `support_reversal`, `gap_lower_bound` |
| Polynomial sign certificate | `gMass8_integral`, `gMass4_integral`, `robust_bernstein_identity`, `robust_coefficient_positive`, `kernel_mass_reversal` |
| Continuum of genuine CFN models | `family_normalization`, `family_scale_positive`, `family_parameter_range`, `kernel8_peak`, `kernel4_peak`, `continuum_same_unique_best`, `continuum_support_reversal` |
| 2.5% surrogate obstruction | `no_close_B_surrogate` |

## Palomar package

`lean/palomar/GaussianSupport/` contains the independent `Challenge.lean`, the proof-backed `Solution.lean`, `comparator.json` and v0.4 `formalization.yaml`. The Challenge imports only Mathlib and duplicates the definition modules exactly; it does not import any project theorem. The Solution imports the library. `lean/scripts/sync_challenge_defs.py` generates and checks this separation. `lean/scripts/Audit.lean` provides the eventual kernel axiom audit.

The archive `submission.zip` contains this directory's paper, pinned Lean project, metadata and independent arithmetic certificates. Packaging does not imply submission, acceptance or successful compilation.

The paper, proof draft and checks were produced with AI assistance and reviewed by agents. No human line-by-line review is claimed.

## Submission handoff

[SUBMISSION.md](SUBMISSION.md) lists the entry points, remaining formal checks, and archive contents. [submission.zip](submission.zip) is the complete handoff package; `MANIFEST.sha256` and `submission.sha256` record its integrity.

## Continuation checkpoint

[docs/NEXT_WORK.md](docs/NEXT_WORK.md) records the stronger unknown-pendant iid boundary route, exact Fisher calculations, and the missing joint asymptotic proof. This is explicitly unproved follow-up work, outside the paper and Palomar targets. The current result remains Partial.
