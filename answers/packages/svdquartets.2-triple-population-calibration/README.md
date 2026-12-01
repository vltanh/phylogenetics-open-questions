# Triple population calibration for site-based species-tree inference

**Verification update (2026-12-01): Partial scope preserved.** The pinned build and all 19 original targets pass. Con-ron, NanoDa and Lean accept the solution; the enforcing whole-library audit checks 121 public/private declarations using only the standard three axioms. See [the current audit](docs/AUDIT.md). The original manuscript/PDF are retained unchanged; their source-creation verification wording is historical.


**Question:** `svdquartets.2` (Chifman–Kubatko, 2014). **Status:** partial research draft.

This package gives a closed-form population calibration, a complete feasible-image
characterization, and a direct estimator for the clock JC69 multispecies
coalescent with one common ancestral population parameter. The result applies
to the full site distribution, **including constant sites**.

Joint estimation of a common population size and speciation times is already
available through [qAge/Peng et al. (2022)](https://doi.org/10.1093/bioinformatics/btac679).
This package does **not** claim first identifiability. Its proposed contribution
is the explicit triple image and inverse, together with an invariance under
independent terminal JC channels. Novelty review is targeted, not exhaustive.

## Main result

For a rooted triple `((a,b),c)`, let `x` be the pair contrast on the cherry,
`z` the common cross-pair contrast, and `y` the symmetric three-state contrast:

- Pair contrast: `1` when the two states agree, `−1/3` otherwise.
- Triple contrast: `1` when all agree, `−1/3` when exactly two agree, `1/3` when all differ.

Let `c > 0` be the pair-coalescence rate in units where the nontrivial JC
substitution eigenvalues are `−1`, and let `s ≤ t` be cherry and root ages.
Ordinary JC pruning and the two coalescent histories give

\[
x=e^{-2s}\frac{c}{c+2},\qquad
z=e^{-2t}\frac{c}{c+2},\qquad
y=e^{-(s+2t)}\frac{c^2}{(c+1)(c+2)}.
\]

Consequently, with `R = y²/(x z²)`,

\[
c=(1-R)^{-1/2}-1.
\]

The **complete image** is exactly

\[
0<z\le x<1,\quad y>0,\quad y^2<xz^2,\quad
4x^2z^2\le y^2(1+x)^2.
\]

Every point satisfying these inequalities has a unique finite positive common
population parameter and unique nonnegative ages. The image includes zero
cherry age and simultaneous divergences. On the JC equality-pattern symmetry
class the three moments determine all 64 ordered DNA-pattern probabilities.

## Strengthenings

- **Terminal observation noise:** the symmetric ratio
  `y²/(x_ab x_ac x_bc)` is unchanged by independent JC channels of nonzero
  fidelity at the three leaves, even when they break the observed clock symmetry.
- **Any number of taxa:** after one triple calibrates the common parameter,
  each distinct-taxon pair gives its MRCA time by one logarithm. For a supplied
  rooted tree this recovers every internal node age. The Lean target proves
  the unrestricted array identity; graph reconstruction and MSC sampling
  consistency are explicitly cited background.
- **Complete pair fibres:** a pair alone permits every attenuation
  `a ∈ [x,1)`, so its site distribution does not calibrate the population.
- **Deterministic error bounds:** exact moment boxes give conservative ratio
  bounds. These are not automatically confidence intervals.

## Files and verification

- `docs/paper.tex` and `docs/paper.pdf`: self-contained manuscript and theorem map.
- `lean/TripleCalibration/`: explicit JC kernels, real coalescent integrals,
  image/inverse proofs, and extensions.
- `lean/palomar/TripleCalibration/`: independent Challenge, Solution, Comparator
  policy, and v0.4 metadata, with **19 exact matched targets**.
- `tools/calibrate.py`: exact-rational moment and feasibility computations;
  numerical inverse outputs use 70-digit Decimal arithmetic.
- `checks/verify.py`: independent ordinary-pruning/coalescent integration checks.
- `VERIFICATION.md`: performed checks, source-review boundaries, and future gates.
- `SOURCE_REVIEW.md`: original question, prior work, and model/novelty limits.
- `SUBMISSION.json`, `submission.zip`, and its checksums: standalone source package.

The pinned build, all 19 original targets, enforcing whole-library audit and con-ron/NanoDa/Lean checks passed. Intentional placeholders occur only in the independent Challenge. The catalogue scope remains Partial; no external registry submission is claimed.

## Run the direct estimator

```sh
python tools/calibrate.py --moments 9/32 1/8 1/16 --epsilon 1/10000
python tools/calibrate.py --fasta alignment.fasta --triple taxonA,taxonB,taxonC
python checks/verify.py
python lean/scripts/sync_package.py --check
```

The exact example has `R=8/9`, `c=2`, `theta=3/4`,
`s=−log(3/4)`, and `t=−log(1/2)` in JC eigenvalue time units.
For empirical clock data the program chooses the largest pair contrast as the
proposed cherry and averages the two cross-pair contrasts. It reports their
discrepancy and rejects infeasible moments without clipping. This is a plug-in
estimator or initializer; it is not an optimized likelihood estimator.

Under the convention `theta = 4 Ne mu`, the relation is `c = 3/(2 theta)`.
The output does not determine absolute `Ne` or times in generations without
an external mutation-rate calibration. The inverse is poorly conditioned near
`R=1`: `dc/dR = 1/[2(1−R)^(3/2)]`. Exact image membership can fail for finite
samples even when the generating model is correct. No variance improvement or
benchmark speedup over qAge is claimed.

**Remaining scope:** general GTR and rate mixtures, unknown invariant-site
fractions, variable-only SNP ascertainment, arbitrary ancestral population
variation, missing data, and statistical efficiency. Terminal-channel
invariance does not extend the time-recovery formula to arbitrary heterotachy.

## Reproduce kernel verification

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/TripleCalibration/comparator.json
```

Lean/Mathlib are pinned to the reference package's `v4.37.0-rc1` manifest.
The permitted axiom policy is `propext`, `Classical.choice`, and `Quot.sound`;
the enforcing audit confirmed that complete library/Solution declarations depend only on these standard axioms. Run both independent kernels with `lake env lake comparator --config=../checks/integration-evidence/comparator-both.json`.
