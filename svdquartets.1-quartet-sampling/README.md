# Exact reconstruction from uniformly sampled quartets

Question: **svdquartets.1** (Chifman–Kubatko, 2014). How should the quartet sampling budget grow with the number of taxa?

## Result and scope

For `n = 3k ≥ 6` taxa, set `p = (n−3)/choose(n,4)` and `μ = k(1−p)^m`. Every randomized reconstruction procedure using `m` independent uniform quartet samples has a **fixed binary target tree** with error probability at least

`2μ / (3(1+μ))`,

even when the sampled quartet topologies are exact. The target is fixed before the sample is drawn. Therefore average or worst-target error at most `δ < 2/3` requires

`k(1−p)^m ≤ 3δ/(2−3δ)`.

The formal finite logarithmic inversion gives an `n³ log n` obstruction along `n=3k`. The code constructs the binary tree hierarchies, proves that different configurations have distinct unrooted quartet systems, proves the actual observation bridge, and derives the randomized-estimator and iid sampling bounds. It does not assume a ternary observation model in place of the quartet geometry.

This is an exact-recovery, uniform-sampling result for exact quartet-label observations. It also extends to target-independent corruption of those labels, but does not imply a lower bound for unrestricted full site-data estimators or model-dependent error channels. The broad catalogue question remains open in other interpretations, including sequence length, noisy quartet assembly and sampling designs. No claim is made that this supplies a practical SVDquartets tuning rule or a matching statistical algorithm.

## Verification status

**Draft: compilation in progress.** Sources have no admitted solution proofs, but an unrestricted Lean theorem is not called verified until the clean build and axiom audit succeed. GitHub Actions is used because the shared local compiler environment is resource constrained. Do not mark the question solved based on this draft checkpoint.

## Layout

- `docs/paper.tex`, `docs/paper.pdf`: paper draft.
- `docs/literature-audit.md`: novelty and scope audit.
- `lean/QuartetSampling/`: mathematical definitions and proofs.
- `lean/palomar/QuartetSampling/`: independent Challenge, Solution, comparator configuration and metadata.
- `lean/scripts/Audit.lean`: permitted-axiom audit declarations.
- `checks/verify.py`: independent exact finite checks.
- `submission.zip`: standalone package, including the repository Apache-2.0 license.
- `checks/build_submission.py`: deterministic archive builder and SHA-256 file manifest.

## Reproduce

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_challenge.py
cd ..
python3 checks/verify.py
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=docs docs/paper.tex
python3 checks/build_submission.py
```

Lean is pinned to `leanprover/lean4:v4.37.0-rc1`; Mathlib is pinned in the manifest. The Palomar Challenge intentionally has theorem proof placeholders. The Solution and main library must have none. Comparator is configured but an external Comparator/Nanoda run is not claimed unless its output is recorded.

## Attribution

Prepared by ChatGPT under the repository maintainer's direction. Exact model identifier and compute cost were not recorded. No external author endorsement or independent human review is claimed. This is a proposed research result, with its bounded literature audit recorded transparently.
