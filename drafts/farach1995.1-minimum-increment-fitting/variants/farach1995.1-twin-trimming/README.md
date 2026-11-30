# Minimum-increment additive tree fitting — Claimed

Question [`farach1995.1`](https://github.com/vltanh/phylogenetics-open-questions/blob/main/questions.tsv): Is the minimum-increment additive tree problem under the uniform norm polynomial-time solvable?

**Claimed (mathematical result; Lean draft not kernel-checked).** NP-complete even at fixed budget 4 with metric inputs; NP-hard to approximate below 17/16. A six-approximation follows from the published two-sided three-approximation. The hardness basis is the published two-sided gap, not claimed as new. The new bridge is the twin-trimming reduction preserving nonnegative tree lengths.

## Main idea

For each taxon i use two labels i0,i1 with one-sided lower bound 2M between them; distinct original taxa have lower bound D(i,j)+2M-e. A two-sided fit at radius e gives an increment fit at budget 2e by attaching two M-length leaves. Conversely choose a point at distance M from the first twin along its segment to the second twin. Each chosen point lies at least M from either endpoint. Triangle gives the lower bound, and extending the segment away from any other point gives the upper bound. This recovers a nonnegative tree with two-sided error at most max(e,t-e) from a budget-t increment fit.

## Layout and verification

- [Draft paper](docs/paper.tex) — complete mathematical argument and complexity corollaries.
- [Source audit](docs/SOURCE_AUDIT.md) — catalogue, existing work, literature, scope.
- `lean/TwinTrimming/Defs.lean`, `Main.lean` — corresponding draft Lean proofs.
- `lean/palomar/TwinTrimming/{Challenge,Solution}.lean`, comparator.json, formalization.yaml — Palomar-style submission sources.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/TwinTrimming/comparator.json
cd ../docs
latexmk -pdf paper.tex
```

The version is pinned to v4.37.0-rc1 as in the reference package. These commands were not run in this session. The Solution has no intentional holes; Challenge stubs are expected. The representation theorem for finite four-point metrics is an explicit premise of the reverse and gap statements, and computational complexity arguments are in the paper. No kernel/comparator verification, independent human review, PDF compilation or Palomar submission has been performed. Review before submitting. No other branch or shared catalogue file is changed.

## Credits

AI-assisted mathematical research and draft formalization, directed by The-Anh Vu-Le. Earlier work and the classical tree-metric theorem are credited explicitly in the paper.
