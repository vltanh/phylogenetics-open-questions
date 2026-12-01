# Continuous time-tree priors with prescribed topology probabilities

**Result status: Partial.** The continuity and density-only-distance parts of `gavryushkin2016.2` are answered for the stated model classes. Choosing an optimal parameterization remains open.

Gavryushkin and Drummond (2016), Problem 15, asks how coalescent and birth–death priors behave in interval (`tau`) and absolute-time (`t`) tree spaces. This directory gives a [six-page paper](docs/paper.pdf), [Lean proof draft](lean/PriorContinuity/Main.lean), and [Palomar package](SUBMISSION.md).

## Main result

For a finite taxon set, continuous chamber densities extend across unresolved-tree faces **exactly when their traces agree on every identified face**. For `f_h(t) = a_h g(t)` with `g` positive at a common star, continuity is equivalent to equal ranked-topology weights `a_h`.

Uniform topology probabilities are **not** necessary. If `w_h` is any desired topology probability vector, choose normalized common chamber densities `g,r`, with `r` vanishing at collision walls. Then

```text
f_h(t) = delta * g(t) + (w_h - delta) * r(t),    0 <= delta <= min_h w_h
```

has a continuous quotient density and exactly `integral f_h = w_h`. If every weight is positive, a positive `delta` gives a density positive on every face. Choose the topology with probability `w_h`, then sample `g` with probability `delta/w_h`, otherwise `r`.

[The implementation](checks/prior.py) uses product exponentials for `g` and product Erlang–2 distributions for `r`, so its sampler requires only categorical and exponential random draws. A taper version can approach the original factorized prior arbitrarily closely, retaining the desired topology masses. The paper proves the exact pointwise L1 identity and the bound by removed mass.

Cumulative-time coordinates have determinant one, preserve full-dimensional chamber volume, and induce a quotient homeomorphism. Thus these continuity criteria give the same answer in tau and t space. Exactly fixed-root hypersurfaces have a constant square-root volume factor, which is stated separately. Distinct histories with equal prior density rule out a distance that depends only on the two density values, including any finite multiplicative approximation with zero diagonal.

## Existing literature and scope

The standard prior formulas are **already known**, and are credited rather than claimed:

- [Koskela (2022), Eq. 9](https://doi.org/10.1080/10618600.2022.2032722): Kingman density in interval coordinates and boundary-crossing sampling.
- [Heled–Drummond (2015), Eq. 5](https://doi.org/10.1093/sysbio/syu089): time/history factorization and uniform uncalibrated ranked histories.
- [Gernhard (2008)](https://doi.org/10.1016/j.jtbi.2008.04.005): the conditioned reconstructed birth–death process.

The proposed new contribution is their joint boundary characterization and the exact-marginal continuous repair. See [the audit](PRIOR_WORK.md). No independent novelty certification is claimed. No fixed taxon-count restriction is imposed.

The named-model conclusions cover continuous positive coalescent demographic rates and reconstructed birth–death models with the specified positive continuous event kernel and conditioning. Discontinuous rates, atoms, singular origin mixtures, and hard calibrations require separate analysis. A continuous calibration on the actual quotient preserves continuity.

## Verification and formalization boundary

**Lean is source-reviewed and uncompiled.** No successful elaboration, kernel verification, Comparator/NanoDa execution, or external Palomar submission is claimed. The [33 target statements](checks/statement-map.json) cover all eight numbered theorem groups. The Challenge is independent of the canonical proof library, and the Solution repeats the entire source proof under the Challenge namespace.

The formal targets include genuine quotient descent, coordinate transport, the Lebesgue pushforward identity, exact normalization integrals, finite-mass positivity, and analytic kernel continuity. They do not replace these conclusions with assumptions. Biological prior identifications, the lineage-partition interpretation from the source, and standard exponential/gamma normalization formulas are stated explicitly as background. The sampler implementation is outside the Lean proof.

Checks performed:

- 15,096 finite history/coordinate cases on 2–5 taxa, grouped into 7,404 independently constructed quotient fibres, including all simultaneous-zero faces on the tested grid.
- 67 exact rational algebra/matrix checks, 200 sampler smoke cases, and three boundary-density fixtures.
- 33 literal target signatures and complete standalone replay alignment; no proof holes or custom axiom declarations in the proof library or Solution.
- Official v0.4 metadata validation, deterministic archive hashes, and PDF visual inspection.

```sh
python3 checks/verify.py
python3 lean/scripts/sync_targets.py --check
```

Prepared but **not run**:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/PriorContinuity/comparator.json
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The final paper is built from `docs/paper.tex` with `pdflatex` twice or `latexmk -pdf`. See [review details](REVIEW.md).

## Layout

- `docs/paper.tex`, `docs/paper.pdf`: manuscript.
- `lean/PriorContinuity/Main.lean`: canonical definitions and proofs.
- `lean/palomar/PriorContinuity/`: independent Challenge, standalone Solution, Comparator config, and v0.4 metadata.
- `checks/prior.py`, `checks/verify.py`: practical sampler and independent checks.
- `checks/statement-map.json`: paper/Lean target map.
- `palomar-submission.zip`, `MANIFEST.sha256`: deterministic submission bundle and source checksums.

The-Anh Vu-Le directed the research. OpenAI ChatGPT developed the arguments, source proofs, manuscript, implementation and checks. The draft needs independent mathematical and machine review. Apache-2.0, as in the parent repository.
