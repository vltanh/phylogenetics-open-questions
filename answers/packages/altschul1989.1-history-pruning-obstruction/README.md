# altschul1989.1 — Every ordered-partition history can survive pruning

**Status: partial mathematical result; source-reviewed Lean proof draft. No Lean compilation, kernel check, Comparator, or NanoDa run is claimed.**

This addresses the natural-affine-gap part of Altschul's 1989 question about data-dependent history savings. On `n` length-two strings `x_i z`, over an alphabet of size `n+1`, every ordered partition is uniquely cheapest for some legal suffix at the common node `(1,…,1)`. A single suffix witnesses each history against *all* competitors, so universal dominance cannot discard any history, even by choosing among a pool of alternatives.

For gap cost `g + e·length`, substitution cost `2(g+e)−δ`, and `0<δ<g`, the exact cost difference is

`score(Q R_P) − score(P R_P) = (g−δ)·A + δ·B + g·D`,

where `A` counts tied pairs introduced by `Q`, `B` counts tied pairs broken by `Q`, and `D` counts reversed pairs. All coefficients are positive. The retained history count is the **known** ordered Bell number `F_n`, with `n! ≤ F_n ≤ n^n`.

All histories also survive exact lower-bound pruning with a particular *feasible supplied* incumbent

`U = 2(g+e)·binom(n,2) + (g+2e)·(n−1)`.

The witness emits private letters singly in row order, then the last row's common letter, then all remaining common letters together. Every history has a synchronous completion strictly below `U`, so the result handles pruning at `lower_bound ≥ U`, including solvers seeking only one optimum. Taking `g=e=1` and the **n-dependent rational mismatch** `4−1/n` gives

`OPT = (4−1/n)·binom(n,2)` and `U/OPT = 1 + 7/(4n−1) → 1`.

## Scope

This rules out a smaller worst-case survivor count inferred only from universal continuation dominance and the relative accuracy of a **given** incumbent. It is **not** a runtime lower bound for arbitrary adaptive algorithms. These instances have an obvious synchronous optimum; a solver may improve the incumbent immediately and then prune tied alternatives. No survival claim is made with an exact incumbent. Dominance quantifies over every legal continuation: a hybrid rule restricting dominance comparisons to completions below the incumbent is not analyzed, because an exposing suffix may itself exceed that incumbent. The two independent pruning tests are covered. The quasi-natural-gap case, fixed alphabet, distributional or empirical savings, and implicit state representations are not settled.

The original question is therefore still **partial**, not solved. Ordered-partition state representations and their counts are credited to earlier literature. The candidate contribution is their simultaneous strict exposure and survival below an arbitrarily accurate feasible supplied incumbent.

## Layout

- `docs/paper.tex` and `docs/paper.pdf`: draft paper, with numbered statements and an explicit formal correspondence table.
- `lean/HistoryPruning/`: concrete affine path semantics, actual alignments and placements, realization proofs, exposure, exact optimum, counting, and incumbent theorems.
- `lean/palomar/HistoryPruning/`: independent Challenge, matching Solution, Comparator configuration, and v0.4 formalization metadata.
- `lean/scripts/`: shared-definition synchronization and axiom-audit entry point.
- `checks/verify.py`: exact-rational exhaustive actual-column audit, all thirteen pair paths, feasible incumbent and ratio, and static package checks.
- `checks/independent_projection_audit.py`: separately written root-agent projection audit retained for independent reproduction.
- `docs/research-log.md`: source and novelty audit, scope decisions, and deferred routes.

## Reproduce the checks

From this directory (the metadata check uses the packages pinned in `checks/requirements.txt`):

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/package.py --check
```

These commands do not compile Lean. The finite audit is exhaustive for all ordered partitions at `n=2,3,4` with several rational parameters. It proves no universal statement by itself; the paper and complete Lean proof scripts supply the universal arguments.

A subsequent submission verifier can run the following from `lean/`:

```sh
lake build
lake env lean scripts/Audit.lean
```

Then run Comparator against `palomar/HistoryPruning/comparator.json` using its supported command line. The pinned Lean/Mathlib environment follows `fischer2025-perfect.3-fixing-taxon-extremum`. No custom axioms, `sorry`, `admit`, or `native_decide` occur in the proof library or Solution. Deliberate `sorry` placeholders occur only in the independent Challenge. Axiom dependencies have not yet been kernel-audited.

## Main formal targets

| Mathematical content | Declaration |
|---|---|
| Actual alignment realization | `completed_history_realization` |
| Prefix formula and synchronous completion | `prefix_formula`, `sync_completion` |
| Exact exposure identity | `exposure_identity` |
| Strict exposure / no dominance | `every_history_exposed`, `no_dominance` |
| Known count bounds, proved here | `history_count_bounds` |
| True optimum over all column matrices | `exact_optimum` |
| True optimum over all time placements | `exact_placement_optimum` |
| Feasible incumbent score | `incumbent_score` |
| Simultaneous survival under both rules | `all_survive_feasible_incumbent` |
| Near-optimal family | `near_parameters`, `near_optimum`, `near_ratio` |

All declarations are in namespace `HistoryPruning`. Exact finite bounds and exact ratio identities are formal targets; the elementary asymptotic notation and limit are explained in the paper rather than claimed as Lean asymptotic-library developments.

## Sources

- S. F. Altschul, *Gap costs for multiple sequence alignment*, J. Theor. Biol. 138 (1989), 297–309. [DOI](https://doi.org/10.1016/S0022-5193(89)80196-1). The catalogue identifies p.305; the original publisher PDF was inaccessible during this audit.
- D. M. Starrett, *Optimal Alignment of Multiple Sequence Alignments*, PhD thesis, University of Arizona (2008), especially shapes and dominance. [Author-hosted primary PDF](https://www2.cs.arizona.edu/~kece/papers/KS03.pdf).
- [Catalogue entry](https://github.com/vltanh/phylogenetics-open-questions/blob/f1b72f26a0a0763302ac7caf90e0f060fc6fd719/questions.tsv), `altschul1989.1`.

The source audit found no existing repository attempt at this question and no matching strict-exposure/near-optimal-incumbent result in the inspected primary material. This is a bounded novelty audit, not a claim that all literature has been exhausted.
