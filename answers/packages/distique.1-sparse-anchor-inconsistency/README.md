# Sparse-anchor distance averaging can mislead neighbor joining

**Question:** `distique.1`, Sayyari and Mirarab (2016), Methods, “Distance-sum”.

For every **m ≥ 4** and **t > 0**, an explicit binary caterpillar on **n = 2m** taxa and a perfect matching of m anchor pairs make DISTIQUE's fixed-matching distance-sum rule followed by neighbor joining return an incorrect tree, even with exact MSC quartet probabilities. All internal edges are positive: one has length t and the others have length **t/(100n²)**.

This settles the absence of a taxon-uniform correctness threshold based only on the number of disjoint anchors. The catalogue scope is **partial**: the source's informal “negligible” conjecture has broader possible interpretations, and the complete consensus-preprocessed, repeated-anchor, FastME implementation is outside this result.

## Result

The anchor matching pairs each leaf of the left cherry with a different leaf of the right cherry, and pairs the remaining leaves consecutively. A pair belonging to different anchors has **two** missing matrices; a paired query has one. Both denominators are included.

The first NJ merge is the true left cherry, with score gap at least **47t/25**. After its contraction, every minimizing second pair joins that cluster to one of the right cherry's leaves, with a gap of at least **73t/150** to every other pair. Either merge creates a quartet incompatible with the generating caterpillar. Every subsequent completion retains that false split.

The scale t is arbitrary, so the family also permits an arbitrarily small maximum internal branch. This is an infinite family theorem, not a fixed-taxon search result.

## Files

- [Paper (PDF)](docs/paper.pdf) and [LaTeX](docs/paper.tex).
- [Lean definitions](lean/Distique/Defs.lean): explicit prefix-edge caterpillar, actual anchor matching, published MSC quartet probability formula, finite averages, NJ scores, contraction and retained splits.
- [Main proofs](lean/Distique/Main.lean), with supporting `Transform`, `Anchors`, `Scores`, and `Stability` modules.
- [Independent specification](lean/palomar/Distique/Challenge.lean), [Solution](lean/palomar/Distique/Solution.lean), [Comparator configuration](lean/palomar/Distique/comparator.json), and [metadata](lean/palomar/Distique/formalization.yaml).
- [Exact and literal-graph checker](checks/verify.py) and [coordinating agent's independent graph audit](checks/independent_graph_audit.py).
- [Primary sources and selection ledger](SOURCES.md), [review scope](REVIEW.md), and [Palomar instructions](PALOMAR.md).

## Formal status and fidelity

The pinned Lean build and axiom audit passed for all 23 targets. The shipped Comparator accepted them in both NanoDa and the default Lean kernel.

There are 23 independent Challenge targets. The Challenge contains the deliberate proof placeholders. Its definitions and theorem statements are copied exactly from the library and are checked by script. The Solution has the same definitions and statements and supplies the library proof terms.

The main hypotheses are only m ≥ 4 and t > 0. Neither the limiting matrix table nor the closeness bound is assumed: they are derived from the explicit caterpillar quartet lengths and literal matching. `prefix_quartets` and `prefix_length` identify the topology and edge-length formulas; `nj_choices` treats unordered minimizers; `all_completions_wrong` proves the retained-split obstruction for every later completion.

The standard MSC quartet probability formula is the same cited model definition in paper and code. The paper's unnumbered statistical interpretation uses the ordinary law of large numbers and continuity; the formal targets are the complete deterministic construction and its strict margins.

## Reproduce checks

From this directory:

```sh
python3 checks/verify.py
python3 checks/independent_graph_audit.py
python3 lean/scripts/sync_challenge.py --check
python3 checks/static_check.py
python3 checks/build_submission.py
```

The independent graph audit uses its own graph paths, four-point quartet extraction, actual MSC probabilities and finite NJ row sums. Both checkers are evidence alongside the arbitrary-m proof, not a replacement for it.

Run the pinned Lean and Comparator checks from the package directory.

```sh
cd lean
lake exe cache get
export LEAN_NUM_THREADS=1
export PATH="$(lean --print-prefix)/bin:$PATH"
lake build
lake env lean -j1 scripts/Audit.lean
lake comparator --config=palomar/Distique/comparator.json
```

The project uses Lean `v4.37.0-rc1` and pins Mathlib to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The PATH setting lets Comparator find the bundled NanoDa executable. Rebuild the paper with two passes of `pdflatex -interaction=nonstopmode -halt-on-error paper.tex` inside `docs/` using an installed TeX distribution.

## Remaining work

- Positive guarantees with an explicit branch-separation margin and anchor-design assumptions.
- Repeated random anchor rounds and the full consensus/FastME pipeline.

The primary-source screening found older candidates already addressed by published work; these were recorded and not repackaged as new results. See `SOURCES.md`.

## Credits and license

The-Anh Vu-Le directed the work. OpenAI Codex agents developed and independently reviewed the construction, proof drafts and checks. Apache-2.0, as in the repository.
