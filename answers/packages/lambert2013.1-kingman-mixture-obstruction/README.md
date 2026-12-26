# A moment obstruction to randomized CPP representations of Kingman coalescents

Question: [`lambert2013.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), Lambert–Stadler (2013), Question Q_n.

**Result.** For every `n ≥ 3`, two distinct uniformly sampled internal node ages of the n-tip Kingman coalescent have strictly negative covariance. Therefore the unordered node ages have **no mixture-of-iid representation**, a larger class than the randomized common-truncation CPP construction asked about in the source. The covariance at n=3 is exactly −5/36. A short induction proves the result for every n; it is not a fixed-size check. A sharp gap also quantifies how far the cross moment of any mean-matching iid mixture must lie above the Kingman cross moment.

**Verification status.** The library and Solution build with the pinned Lean toolchain, and the declaration audit found only `propext`, `Classical.choice`, and `Quot.sound` as transitive dependencies. Comparator replay verified all seven targets in Lean and Nanoda. The Challenge has seven intentional proof placeholders. The manuscript and PDF record the initial source audit.

## Deliverables

- [Draft paper](docs/paper.pdf), [LaTeX source](docs/paper.tex).
- [Definitions and exact model hypotheses](lean/KingmanMixture/Defs.lean).
- [Finite-list identities and uniform covariance proof](lean/KingmanMixture/Algebra.lean).
- [Integral derivation and arbitrary mixing obstruction](lean/KingmanMixture/Measure.lean).
- [Actual independence-to-moment constructor](lean/KingmanMixture/Independence.lean), deriving all aggregate integrability and cross-moment fields.
- [Exponential-law instantiation](lean/KingmanMixture/Exponential.lean), evaluating Mathlib exponential moments and deriving the obstruction directly from `HasLaw` and mutual `iIndepFun` independence.
- [Palomar Challenge](lean/palomar/KingmanMixture/Challenge.lean), [Solution](lean/palomar/KingmanMixture/Solution.lean), [metadata](lean/palomar/KingmanMixture/formalization.yaml), [comparator](lean/palomar/KingmanMixture/comparator.json).
- [Exact independent checks](checks/verify.py), [source/package audit](checks/audit.py).

## Precise formal scope

The formal construction makes an explicit list of node ages by inserting a new youngest age and shifting every old age by the new gap. It assumes only explicit first, second and independence-derived cross moments of the gaps, plus the integrability used by the proof. It derives the age-list moment recursions, their strict sign for every n, and impossibility of matching those moments by `∫f` and `∫f²` over **any probability space**. The source does not assume the covariance sign or a mixture obstruction.

The ordinary probability application to Question Q_n is proved in the manuscript: independent exponential gaps satisfy the hypotheses, and every mixture of iid laws yields the excluded mean-square representation. The independent exponential-law instantiation **is encoded in Lean**: the first two moments are proved from normalized Gamma densities, and actual mutual independence discharges cross moments and all aggregate integrability. Construction of an infinite product probability space, conditional-kernel representations, and uniform random index sampling remain outside the formalization. Thus the paper's numbered **moment-model theorems** match the Lean statements; the original full-law claim is a complete hand proof with an explicit remaining formalization boundary. There is no claim of a kernel-verified solution to Q_n.

The result also excludes measurable invertible common time transformations of the ages, by pulling an alleged iid mixture back through the inverse. This consequence is explained in prose only. Dependence among nodes conditional on a latent variable is outside the iid-mixture class.

## Reproduction

```bash
python checks/verify.py
python checks/audit.py
latexmk -pdf -interaction=nonstopmode -halt-on-error -cd docs/paper.tex
```

The exact rational checks use the Python standard library. Install SymPy to also run the symbolic identity checks; those checks were run successfully for this draft.

From a checkout with Lake-managed dependencies, use these commands to reproduce the build and verification:

```bash
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/KingmanMixture/comparator.json
```

Toolchain and Mathlib are pinned to `v4.37.0-rc1`. The local audit used the exported Challenge and Solution environments for Comparator replay because the dependency cache was shared.

## Source and novelty audit

- Lambert–Stadler: [DOI](https://doi.org/10.1016/j.tpb.2013.10.002), [primary preprint](https://arxiv.org/abs/1308.1289), pp. 37–39 of the preprint.
- Steel's 2020 commentary: [DOI](https://doi.org/10.1016/j.tpb.2019.07.002), [author-hosted text](https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/lambert_stadler.pdf).
- A targeted search on 2026-11-29 found the conjecture restated and did not find this all-n covariance argument. This does not certify novelty.

No original-paper author has been contacted. OpenAI Codex with parallel research agents generated the research draft and proof scripts at the maintainer's request. Exact-arithmetic verification is independent of the main covariance recursion; source review is distinct from a kernel check.
