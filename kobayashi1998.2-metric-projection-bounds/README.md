# Metric compatibility strengthens alignment projection bounds

**Question:** `kobayashi1998.2` (Kobayashi and Imai, 1998): develop stronger and more efficient estimators for exact multiple sequence alignment.

The sum-of-pairs costs induced by one common alignment obey triangle inequalities whenever the score on letters **and gaps** is a metric. Adding these constraints strengthens the usual projection/cost-partitioning LP without computing larger alignment subproblems.

The concrete result uses five strings, **AB, ABA, B, BAB, BAA**, with unit mismatch and unit linear gap cost. All exact pair and triple optima give a projection-only bound of **17**. One additional triangle inequality raises the bound to **18**, the true optimum. This improvement survives integer rounding.

The general results allow arbitrary finite numbers of sequences, arbitrary lengths, any finite pattern family, and rational metric column costs. They prove:

- Actual alignment pair costs obey the metric inequalities.
- Finite rational dual certificates give valid lower bounds; an external LP solver is not trusted.
- A fixed certificate, and any finite pointwise maximum of fixed certificates, preserves one-step consistency when its input bounds are consistent.
- Every pair and triple optimum in the strict example is certified by Bellman tables and an attaining alignment.

## Status and scope

This is a theoretical strengthening within the original authors' estimator program. The broad research direction remains **partial**. No general speedup or improved biological alignment accuracy is claimed. Affine gaps and nonmetric scoring matrices are outside the metric-column theorem.

Higher-dimensional projection bounds themselves are established work: Kobayashi–Imai (1998) already use them, and Skjelnes–Gnad–Seipp (ECAI 2024) already optimize weights for arbitrary pattern collections. This package attributes those results and compares against that stronger baseline. Its mathematical contribution is the extra compatibility information and the strict instance; historical priority beyond the sources reviewed has not been independently established.

The general lemmas use actual lists of alignment columns. The concrete optimum theorem defines alignments by the standard monotone lattice paths that consume the input strings. It quantifies over every finite valid path, including any number of idle all-gap moves. A separate formal equivalence with the `Aligns` column predicate is not asserted.

## Files

- `docs/paper.tex`, `docs/paper.pdf`: self-contained draft and theorem-to-Lean correspondence.
- `lean/MetricProjection/Defs.lean`: alignment, scoring, metric and certificate definitions.
- `lean/MetricProjection/Main.lean`: restriction, admissibility and consistency proofs.
- `lean/MetricProjection/Grid.lean`: finite-state Bellman certificates and projection of paths.
- `lean/MetricProjection/WitnessData.lean`: finite tables and attaining paths.
- `lean/MetricProjection/Witness.lean`: kernel checks and the exact 17-versus-18 theorem.
- `lean/palomar/MetricProjection/`: Challenge, Solution, comparator configuration and registry metadata.
- `checks/reproduce.py`: independent exact reproduction using Python's standard library.

## Reproduce

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/MetricProjection/comparator.json
cd ..
python3 checks/reproduce.py
```

Lean and Mathlib are pinned to `v4.37.0-rc1`. The only admitted statements belong to the intentionally unproved Palomar Challenge; library and Solution proofs must have no `sorry` or extra axioms. See `VALIDATION.md` for the actual checks run in this environment.

## Original and closest sources

- Kobayashi and Imai, *Improvement of the A* Algorithm for Multiple Sequence Alignment* (1998), pp. 120–130; the research direction is on p. 130. [DOI](https://doi.org/10.11234/gi1990.9.120)
- Carrillo and Lipman, *The Multiple Sequence Alignment Problem in Biology* (1988). [DOI](https://doi.org/10.1137/0148063)
- Colbourn and Kumar, *Lower bounds on multiple sequence alignment using exact 3-way alignment* (2007). [DOI](https://doi.org/10.1186/1471-2105-8-140)
- Skjelnes, Gnad and Seipp, *Cost Partitioning for Multiple Sequence Alignment* (ECAI 2024), especially the post-hoc LP and Theorem 9. [Paper](https://mrlab.ai/papers/skjelnes-et-al-ecai2024.pdf)

## Credits

The-Anh Vu-Le directed the research. OpenAI Codex developed the mathematics, Lean proofs, computations and draft. No human line-by-line review is claimed. Apache-2.0, as in the parent repository.
