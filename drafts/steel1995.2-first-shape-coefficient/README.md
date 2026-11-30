# The first shape-dependent coefficient of the multistate parsimony distribution

**Question:** `steel1995.2` (Steel and Charleston, 1995). **Status:** partial advance; a draft proof with source-reviewed, uncompiled Lean.

For every unrooted binary tree with `n ≥ 4` leaves and every uniform alphabet of `r ≥ 2` states, the parsimony-length counts through degree three have exact closed formulas. Counts of lengths zero, one and two depend only on `n,r`. Length three depends on the tree only through its cherry count `c`.

For two equal-sized trees,

`N₃(T,r) − N₃(U,r) = −2r(r−1)(r−2)(c(T)−c(U))`.

Thus, for every `r ≥ 3`, the third coefficient determines exactly the number of cherries. With four states,

`N₃(T,4) = 24(6n³ − 63n² + 220n − 251 − 2c)`.

This addresses the original request for shape-dependent multistate formulas uniformly over all binary tree shapes, taxon counts, and alphabet sizes in the stated range. The complete distribution, nonuniform leaf frequencies and nonbinary trees remain open here.

## Deliverables

- [Draft paper](docs/paper.pdf), [LaTeX source](docs/paper.tex).
- [Definitions and explicit Fitch merge](lean/FirstShape/Defs.lean), [proof draft](lean/FirstShape/Main.lean).
- [Independent Challenge](lean/palomar/FirstShape/Challenge.lean), [Solution](lean/palomar/FirstShape/Solution.lean), [Comparator configuration](lean/palomar/FirstShape/comparator.json), [formalization metadata](lean/palomar/FirstShape/formalization.yaml).
- [Exact checks](checks/verify.py), [symbolic invariant checks](checks/verify_symbolic.py), [results](checks/results.json).
- [Source correspondence check](lean/scripts/check_source.py), [source-audit results](checks/source_audit.json), [future axiom audit](lean/scripts/Audit.lean).
- [Selection and remaining work](docs/research-notes.md).

## Formal scope

The Lean draft proves a simultaneous polynomial invariant by structural induction on a concrete recursive binary-tree type. Its count semantics is the explicit truncated Fitch orbit recurrence; it does **not** assume the closed formulas, a tree-width bound, a cherry count bound, or an NNI-connectivity interface. The geometric statistics are related to the actual recursive leaf and cherry counts by separate proofs.

The interpretation of the standard orbit recurrence as ordinary minimum-extension parsimony counts is classical background, derived in the paper and credited to Steel–Goldstein–Waterman (1996). The package does not separately formalize Fitch's minimum-extension correctness or the general root-set counting bijection. This boundary is stated in the manuscript and metadata.

Every numbered new mathematical result in the paper has the same statement and proof strategy in the draft. The underlying recurrence and tree definitions are copied verbatim into an independent Challenge. The Solution repeats all twelve signatures verbatim and imports their proof implementations.

| Paper | Declaration in `FirstShape` |
| --- | --- |
| Lemma 2.1 | `profile_invariant` |
| Lemma 2.2(a) | `stats_n` |
| Lemma 2.2(b) | `stats_c` |
| Lemma 2.2(c) | `large_stats` |
| Theorem 2.3 | `corrected_count` |
| Theorem 1.1(a) | `first_count_formula` |
| Theorem 1.1(b) | `second_count_formula` |
| Theorem 1.1(c) | `third_count_formula` |
| Corollary 1.2 | `third_difference` |
| Corollary 1.3 | `third_identifies_cherries` |
| Corollary 1.4 | `third_order` |
| Corollary 1.5 | `four_state_formula` |

## Validation and reproduction

Completed: 1588 exact formula comparisons against an uncompressed root-set recurrence; 56 comparisons with direct enumeration of actual leaf colorings; 1191 difference comparisons; symbolic checking of the universal polynomial identities; exact Challenge-definition and theorem-signature comparison; no proof admissions or problem-specific axioms; formalization metadata validates against the v0.4 schema. The PDF was rendered and inspected.

**Not run:** Lean compilation, Lean/NanoDa kernel checking, or Palomar Comparator. Consequently this is a verified mathematical/source draft, not a claim of a machine-verified Lean development. No Palomar submission or acceptance is claimed.

```sh
python3 checks/verify.py
python3 checks/verify_symbolic.py
python3 lean/scripts/check_source.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The Lean and Mathlib versions are pinned to `v4.37.0-rc1` with the reference package's dependency manifest. When compilation is desired:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/FirstShape/comparator.json
```

Palomar project path: `steel1995.2-first-shape-coefficient/lean`. This directory is intended as one question and one PR. The registry metadata has no proof holes in the supplied Solution; intentional holes occur only in the Challenge specification.

## Credits and license

The-Anh Vu-Le directed the research. OpenAI Codex (GPT-6 Astra Pro) derived and checked the formula and prepared the manuscript, Lean draft and submission package. No independent human review is claimed. Apache-2.0; see the repository license.
