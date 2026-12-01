# Minimum-increment additive tree fitting — Claimed

Question [`farach1995.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv): Is the minimum-increment additive tree problem under the uniform norm polynomial-time solvable?

The twin-trimming reduction transforms arbitrary two-sided fitting instances into metric inputs for the one-sided problem. It preserves threshold feasibility and transfers a two-sided gap. Applied to Agarwala et al.’s two-sided hardness, it gives NP-completeness at metric-input budget 4 and hardness of approximation below 17/16. Ma, Wang and Zhang (1999) reported one-sided NP-completeness and gave a factor-three approximation. [Published resolution and centering identities](../../README.md), [Ma, Wang and Zhang (1999)](https://doi.org/10.1023/A:1009837726913).

## Main idea

For each taxon i use two labels i0,i1 with one-sided lower bound 2M between them; distinct original taxa have lower bound D(i,j)+2M-e. A two-sided fit at radius e gives an increment fit at budget 2e by attaching two M-length leaves. Conversely choose a point at distance M from the first twin along its segment to the second twin. Each chosen point lies at least M from either endpoint. Triangle gives the lower bound, and extending the segment away from any other point gives the upper bound. This recovers a nonnegative tree with two-sided error at most max(e,t-e) from a budget-t increment fit.

## Layout and verification

- [Draft paper](docs/paper.tex) — complete mathematical argument and complexity corollaries.
- [Source audit](docs/SOURCE_AUDIT.md) — catalogue, existing work, literature, scope.
- `lean/TwinTrimming/Defs.lean`, `Main.lean` — definitions and proofs.
- `lean/palomar/TwinTrimming/{Challenge,Solution}.lean`, comparator.json, formalization.yaml — Palomar-style submission sources.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
cd ../docs
latexmk -pdf paper.tex
```

The Lean v4.37.0-rc1 build and local axiom audits passed for all five formal targets. The reverse and gap statements take finite tree realization as a premise. The manuscript renders from TeX and gives the representation and complexity arguments. Independent rational checks passed for the metric construction, forward lift and reverse slack. The metadata validates against schema v0.4. Comparator and NanoDa validation remain pending.

## Credits

AI-assisted mathematical research and draft formalization, directed by The-Anh Vu-Le. Earlier work and the classical tree-metric theorem are credited explicitly in the paper.
