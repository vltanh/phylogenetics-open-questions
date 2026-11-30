# Global word spectra under TKF91

Question `fan2020.1` (2020); also addresses the conjectural direction recorded in `xue2026.5`.

**Current work status:** parked after the end-to-end assessment in `END_TO_END_CHECKPOINT.md`. The 89-target formal packet remains partial; the checkpoint records the concrete route and remaining model interfaces.

## Mathematical draft result

For every fixed maximum word length `K` and any two fixed TKF91 trees on the same leaf set with positive pendant edges, their global word-count observations retain a nonzero overlap in the equilibrium long-sequence limit `lambda / mu → 1`.

The result covers the full joint counts of **all words of lengths 1 through K across all taxa**, and still holds if the estimator additionally knows the ancestral length, every leaf length, and a fixed number of endpoint letters. A fixed number of independent replicate loci does not remove the obstruction. All mutation parameters may be known.

Thus these summaries cannot consistently distinguish two different candidate topologies or metrics. Growing word lengths, growing numbers of independent loci, and blockwise counts are outside the claim. The overlap constant can be tiny; the theorem does not give a practical sample-size prediction.

A separate fixed-ancestral-length result holds at any fixed positive insertion/deletion ratio, including supercritical rates, when the candidate trees have the same root-to-leaf depth for each taxon. At equal insertion and deletion rates, depth matching is unnecessary. This result also holds without an immortal link, always assuming iid root letters with the stationary substitution composition. At unequal insertion and deletion rates this gives an exact pairwise characterization: differing tip-depth profiles can be consistently distinguished from length alone, with error `O(1/m)`; matching profiles cannot be consistently distinguished from any fixed global word spectrum. It is explicitly distinguished from the equilibrium experiment.

## Proof

Root sites produce independent tuples of contiguous descendant words. Positive indels give each finite word tuple positive support. On the de Bruijn graph, integer circulations have `q^K − q^(K−1) + 1` independent coordinates per taxon. Positive Euler tours supply pairs differing by one such coordinate.

Each pair is placed between two fixed marker emissions. Switching the middle word changes exactly one count coordinate, independently of every surrounding family. A finite amount of probability can therefore be extracted as independent fair-coin switches on disjoint triples of root families. Conditional means concentrate by Chebyshev, while elementary central-binomial estimates give a lower bound on every count vector in a common box. The number of such vectors cancels the point-mass scaling. Mixing over typical equilibrium root lengths retains positive overlap.

This proof uses no central limit theorem and needs no unverified parameter-uniform limiting approximation. It credits the earlier length obstruction and CFN word-count obstruction to Fan, Legried and Roch.

## Continuation: closed formal bridges

The central-binomial estimate is now assembled for **every admissible size**, with the manuscript's explicit constants. The proof derives a mode lower bound from the exact even-binomial recurrence, handles odd sizes and reflection, and controls successive ratios. `finite_smoothing` no longer assumes the local point-probability estimate it needs.

The observation law is also concrete: a finite product of actual binomial outcomes is mapped to `baseline + counts`. Its pushforward masses and finite mixtures are proved normalized. The countable extension uses nonnegative history weights with `HasSum p 1`, proves summability and normalization on the integer observation space, and derives a shared-box overlap lower bound. There is no finite-history cutoff or divergent-`tsum` loophole. The two good-event probabilities and explicit central-region arithmetic remain visible hypotheses; deriving them from the full TKF91 construction is still outside current formal coverage.

Appendix A.1–A.3 states these exact bridges. A separate auxiliary coordinate-function inequality is explicitly distinguished from the normalized experiment theorem.

## Files and status

- `docs/paper.pdf`, `docs/paper.tex`: complete nine-page mathematical draft with the exact mixture bridge in Appendix A.
- `lean/IndelSpectra/`: source-reviewed, uncompiled proof components, including the complete all-size central-binomial estimate, actual finite/countable observation laws, and word-reader/template identities.
- `lean/palomar/IndelSpectra/`: standalone Challenge, Solution, comparator, and v0.4 metadata for **89 targets**.
- `COVERAGE.md`: exact theorem correspondence and missing formal steps.
- `checks/verify.py`: independent integer, rational, and literal-string checks.
- `RESEARCH_NOTE.md`: preserved earlier regeneration/LLT derivation, superseded by the shorter current proof.
- `submission.zip`: reproducible standalone source package for the declared targets. `PACKAGE_MANIFEST.json` records per-file hashes and the incomplete formal scope; `submission.sha256` checks the archive.

**The Lean draft does not yet cover the whole TKF91 manuscript.** In particular, the continuous-time family construction, complete probability/moment bridges, all-size circulation realization, and final asymptotic assembly remain paper-level arguments. The package must not be reported as a kernel-verified or full formal proof of the main theorem. The declared-component Palomar package is prepared for review, but the full requested paper–Lean correspondence remains unfinished.

## Reproduction

```sh
python -m pip install -r checks/requirements.txt
python checks/verify.py
python checks/binomial_bridge.py
python checks/check_sources.py
python checks/package.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

Future formal checks, not executed in this task:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The Comparator configuration has an empty `definition_names` list because there are no definition holes; all Challenge definitions are concrete and copied into the Solution. It is supplied for a future external Comparator check; no unverified invocation or completed check is claimed.

Lean is pinned to `v4.37.0-rc1`; the manifest pins Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` and its transitive dependencies. No compilation was performed. The independent Challenge contains intentional proof placeholders; the library and Solution contain none.

## Validation

Exact checks passed for 8 de Bruijn graphs, 65 integral basis/Euler witnesses, 520 arbitrary-context replacements, 240 closed-word reconstructions, 153 shorter-spectrum recoveries, 8,384 binomial coordinates, 1,104 binomial ratio products, and 320 finite mass/extraction examples. These are finite checks of constructions and formulas, not numerical evidence substituted for the theorem.

New exact checks pass for 257 even-mode invariants, 4,256 ratio products, 33,152 reflections, 155 finite pushforward experiments with 3,615 outcome masses, two actual mixtures on a shared nine-point box, and 64 geometric-history tail identities. Separately labelled floating-point sanity checks cover 8,128 all-size bounds and 22,572 central-window cases.

The source audit matches all 89 Challenge/Solution target signatures and all copied definitions and detects admissions in solution files. The metadata validates against the official v0.4 schema. No external Palomar submission or acceptance is claimed.

## Sources and attribution

- Fan, Legried and Roch (2020), [doi:10.1007/s11538-020-00801-3](https://doi.org/10.1007/s11538-020-00801-3), [arXiv:2005.11625](https://arxiv.org/abs/2005.11625).
- Fan, Legried and Roch (2022), [doi:10.1214/22-AAP1805](https://doi.org/10.1214/22-AAP1805), [arXiv:2010.14460](https://arxiv.org/abs/2010.14460).
- Xue, Legried and Fan (2026), [doi:10.1177/15578666261504447](https://doi.org/10.1177/15578666261504447), [arXiv:2410.09620](https://arxiv.org/abs/2410.09620).

The-Anh Vu-Le directed the work. OpenAI Codex agents derived the independent-family/circulation argument, found the buffered-triple simplification and elementary smoothing proof, prepared the manuscript and Lean drafts, and performed the documented checks. Human specialist review remains pending.

License: Apache-2.0, as in the repository root.
