# Compatibility corrections for harmonic-mean coalescent integration

This package gives a partial answer to [`liu2008.1`](QUESTION.json), the 2008 question asking for an automatic choice of the number of inner species-tree samples in the original two-stage BEST calculation. Its main finding is an obstruction that increasing or adapting the inner count cannot remove. If the gene-tree likelihood is zero for some species trees, the ordinary posterior harmonic mean targets the required evidence divided by the prior probability of compatibility.

The strongest consequence is quantitative. In a two-species multispecies-coalescent model with an exponential divergence prior, the ideal uncorrected two-stage formula can concentrate the inferred divergence at zero as the number of loci grows **even when the sequence likelihood is identically one**. We derive an exact polynomial density, its harmonic-number normalizer, and an explicit probability bound.

The manuscript and Lean proof draft were checked at source level. **Lean, Comparator, and NanoDa have not been run**, as compilation was not requested. The paper distinguishes the proved analytic core from the elementary probability interpretations that connect it to the coalescent experiment. This is a partial result, not a claim to have solved optimal adaptive sample allocation.

## Results

For a proper prior `π`, a nonnegative likelihood `L`, evidence `Z = ∫ L dπ > 0`, and compatibility probability `c = π{L > 0}`:

- The posterior reciprocal moment equals `c/Z`; its inverse is `Z/c`. Multiplication by `c` is the exact support correction.
- Every pairwise evidence ratio is preserved precisely when the compatibility probabilities are constant across the candidates. Unequal probabilities can reverse evidence rankings.
- In an actual two-species coalescent model with a two-atom divergence prior, every positive sample count gives error factor `1/p`, where `p` is the compatible prior mass. This remains true for the realized count of every positive finite adaptive stopping rule. The factor can be any prescribed value greater than one, while the inner likelihood trace has zero variance.
- With an exponential divergence prior, the continuous likelihood in transformed coordinates is `K x⁻ⁿ` on `[a,1]`. The distortion is `1/(1−a)` for every locus count.
- For `L = m+1 ≥ 2` loci and no sequence information, the unnormalized minimum-gene-age density in transformed coordinates is `((m+1)/m) Σₖ₌₀ᵐ⁻¹ zᵏ`. Its normalizer is `((m+1)/m) Hₘ`. The resulting CDF obeys

  `Qₘ(b) = (Σⱼ₌₁ᵐ bʲ/j)/Hₘ ≤ b/((1−b)Hₘ) → 0` for every `0 ≤ b < 1`.

The last bound implies that the uncorrected divergence tail above any fixed positive age goes to zero, whereas the intended exponential prior tail stays fixed. The explicit transformation and event inclusion used for this interpretation are stated in the paper.

## Original question and prior work

Liu, Pearl, Brumfield and Edwards ([2008, pp. 2082–2083](https://doi.org/10.1111/j.1558-5646.2008.00414.x)) approximate the joint gene-tree prior using species trees sampled conditionally on the gene trees. The question asks for automatic selection of the inner count. The published reciprocal-sum expression omits the normalization by the count; the paper explicitly restores that conventional normalization and then establishes the separate support obstruction.

The general reciprocal-importance-sampling identity is classical. The proposed contribution is its concrete application to this original nested coalescent formula, the exact obstruction at every adaptive count, and the quantitative continuous-prior no-data collapse. Novelty has not been independently certified.

Liu's [BEST 2.0 paper](https://doi.org/10.1093/bioinformatics/btn484), also published in 2008, explicitly replaced the two-stage versions 1.6 and 1.7 with joint gene/species-tree sampling. These results do not diagnose an audited modern executable. Historical source code has not been audited. Further prior-work screening and extensions are recorded in [RESEARCH_NOTES.md](RESEARCH_NOTES.md).

## Paper and formal correspondence

The manuscript is [docs/paper.tex](docs/paper.tex); the rendered paper is [docs/paper.pdf](docs/paper.pdf). The Lean library is [lean/BestSupport/Main.lean](lean/BestSupport/Main.lean). All 34 theorem targets are copied into standalone Challenge and Solution modules by a reproducible generator.

| Paper result | Main Lean declarations |
| --- | --- |
| Theorem 1: support identity and correction | `reciprocal_moment_support`, `harmonic_target_support`, `support_correction`, `harmonic_exact_iff` |
| Theorem 2: preserved odds and possible reversal | `odds_distortion`, `odds_preserved_iff`, `all_odds_preserved_iff`, `unequal_support_reverses_order` |
| Proposition 3: count normalization | `harmonic_mean_constant`, `reciprocal_sum_constant` |
| Theorem 4: genuine coalescent obstruction | `two_atom_evidence`, `two_atom_posterior`, `arbitrary_stopping_obstruction`, `arbitrary_error_factor`, `identical_inner_traces` |
| Theorem 5: continuous unbounded distortion | `cut_evidence_pos`, `cut_reciprocal_moment`, `continuous_bias_factor`, `continuous_arbitrary_factor` |
| Theorem 6: polynomial density, normalizer, CDF and limit | `distorted_minimum_polynomial`, `distorted_minimum_normalizer`, `minimum_cdf_formula`, `minimum_cdf_bound`, `minimum_cdf_tends_zero` |

The support identity is proved using real integrals over an arbitrary measure; the cancellation is not assumed. Coalescent likelihoods are actual products of two-lineage exponential densities. The continuous and polynomial calculations use real interval integrals. The Lean formulas allow some harmless generalizations of the paper hypotheses, such as nonzero real evidence rather than positivity in purely algebraic identities. They do not formalize MCMC convergence or an entire stochastic coalescent construction. The paper identifies those background bridges explicitly.

## Verification

The independent checker passed 400 exact finite support models, 120 exact constant-trace calculations, 15 actual coalescent atomic models, 28 continuous interval models, 600 exact polynomial CDF cases, and 24 joint-density integrals. Numerical integrations use 70-digit arithmetic. These checks support the derivations; they are not a substitute for Lean elaboration or proof checking.

```sh
python3 checks/verify.py
python3 lean/scripts/sync_submission.py --check
```

The checks need Python 3 and `mpmath`. The full recorded results are in [checks/results.json](checks/results.json); [VERIFICATION.md](VERIFICATION.md) records the review and its limits. Lean and Mathlib are pinned to `v4.37.0-rc1`, following the reference package.

## Palomar package

The project path is `liu2008.1-support-corrected-integration/lean`. The submission files are under [lean/palomar/BestSupport/](lean/palomar/BestSupport/): standalone `Challenge.lean`, standalone `Solution.lean`, `comparator.json`, and `formalization.yaml`. The Challenge intentionally contains specification holes. The library and Solution contain none. The Solution imports only Mathlib and includes the actual proofs.

The prepared workflow and remaining validation steps are described in [PALOMAR_SUBMISSIONS.md](PALOMAR_SUBMISSIONS.md). Compilation and submission were not performed.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6 Astra Pro) drafted the mathematics, manuscript, Lean source and checks. No external mathematical review or author endorsement is claimed. Apache-2.0; see [LICENSE](LICENSE).
