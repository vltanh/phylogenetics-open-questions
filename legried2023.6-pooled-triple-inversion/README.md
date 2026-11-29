# Exact pooled rooted-triple frequencies and branch-length inversion

**Catalogue target:** `legried2023.6`, with a pooled counterpart of the inversion requested in `legried2023.5`.

**Scope:** a complete count-law characterization for all-copy **rooted triples** on `((A,B),C)`. This is partial progress on the broader questions. The original survival-conditioned uniform-sampling inverse, the full unrooted-quartet spectrum, unknown-rate inference, and gene-tree estimation error remain open here. ASTRAL-multi consistency was already proved in 2021 and is not claimed as new.

## Result

Let `N` be the ancestral copy count, `W` a nonnegative weight on its binary genealogy, and `M_k = E[W N^k]`. Let `X` be the independent offspring count on the internal branch, with positive mean `m` and finite second moment. Put `τ = Var(X)/m²`. With finite `M_3`, positive `M_1`, and positive finite terminal offspring means, pooling every singly labelled rooted triple gives

\[
p_{AC}=p_{BC}=\frac{M_3-M_1}{3(M_3+\tau M_2)},\quad
p_{AB}=1-2p_{AC},\quad
\delta=p_{AB}-p_{AC}=\frac{M_1+\tau M_2}{M_3+\tau M_2}.
\]

The terminal offspring laws cancel. The formula holds for every ancestral binary shape and every discrete mixture of such shapes; the model does not assume a Yule stem-shape distribution. Zero-copy families contribute zero selections, without survival conditioning.

If positively weighted genealogies can have at least two ancestral copies, the signal uniquely recovers

\[
\tau=\frac{\delta M_3-M_1}{M_2(1-\delta)}.
\]

That condition is exact: otherwise `δ = 1` for every admissible internal offspring law. For the published linear birth–death count law with known duplication/loss rates, Lean verifies the infinite first and second moments, the rate-to-dispersion bridge, the explicit time inverse, its feasible range, and uniqueness. Two experiments need only share their first three weighted ancestral moments and known rates; their stem shapes, weights, and terminal laws may differ.

The proof starts with normalized nonnegative count weights, explicit independent sampling, and a deterministic gene-tree topology-count recursion. The main theorem does not assume an expected-topology equation. The continuous-time process itself is outside the formal scope.

## Deliverables

- [Draft paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex).
- [Complete Lean entry point](lean/GDLPooled.lean).
- [Actual-model time inverse and uniqueness](lean/GDLPooled/BirthDeath.lean).
- [Palomar Challenge](lean/palomar/GDLPooled/Challenge.lean), [Solution](lean/palomar/GDLPooled/Solution.lean), [Comparator configuration](lean/palomar/GDLPooled/comparator.json), and [formalization metadata](lean/palomar/GDLPooled/formalization.yaml).
- [Verification record](VERIFICATION.md), [independent exact checks](checks/check_formula.py), and [illustrative evaluator](checks/evaluate.py).
- [Scope and remaining problems](OPEN_PROBLEMS.md).

## Submission verification

All **16 targets passed clean sandboxed Comparator**, including exact statement
comparison, permitted standard axioms, Lean and NanoDa kernels. The
[accepted report](docs/comparator-ci-report.json) comes from
[GitHub Actions run 46281869933](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46281869933/job/141405650337).
No Palomar submission or acceptance is claimed.

## Reproduce

The project pins Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

```bash
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge.py --check
python3 ../checks/check_formula.py
lake comparator --config=palomar/GDLPooled/comparator.json --json
```

The library and Solution contain no proof holes or added axioms. The 16 intentional holes occur only in the Challenge. The Challenge imports the shared definition module `GDLPooled.ModelDefs`, which imports `AlgebraDefs`, `RateDefs`, and Mathlib. These three project modules contain no named research-result theorem. Their shared model definitions include normalization proofs inside the discrete-law constructors. This boundary is explicit so Comparator compares the same Lean constants without trusting any expected-topology or inverse theorem.

The numerical evaluator is an illustration, not a verified floating-point implementation:

```bash
python3 checks/evaluate.py --moments 2 4 8 --birth 0.7 --death 0.2 --time 1
python3 checks/evaluate.py --moments 2 4 8 --birth 0.7 --death 0.2 --signal 0.5
```

The exact Python check independently builds colored gene trees, enumerates all selected leaves, and determines their cherry from lowest common ancestors. It checks 20 stem/terminal cases, a weighted random-stem mixture, and 20 numerical time inversions.

## Paper–Lean correspondence

| Paper | Principal declarations in `GDLPooled` |
|---|---|
| Proposition 1: every fixed ancestral binary shape | `summarize_GDL_stem` |
| Theorem 2: actual pooled counts, positive denominator, and frequencies | `TripleExperiment.score_ac_real`, `score_ab_real`, `total_closed`, `total_pos`, `discordance_closed`, `concordance_closed`, `signal_closed` |
| Theorem 3: exact ancestral obstruction and dispersion inverse | `root_moment_degeneracy`, `TripleExperiment.branching_iff`, `recover_dispersion_from_counts`, `signal_eq_one_iff`; `tripleSignal_strictMono`, `tripleSignal_range` |
| Explicit modified-geometric distribution | `geometricWeight_normalized`, `geometric_moment_one`, `geometric_moment_two`, `birth_death_count_dispersion` |
| Theorem 4: actual-model time inverse and uniqueness | `TripleExperiment.recover_birth_death_time`, `birth_death_time_identifiable`, `birth_death_zero_rates` |
| Theorem 5: exact attainable range | `pooled_time_signal_range`, `branchDispersion_range`, `branchDispersion_subcritical_range`, `branchDispersion_supercritical_range` |

## Prior work and review status

[Legried et al. (2021)](https://doi.org/10.1089/cmb.2020.0424), Section 3.3, already proves ASTRAL-multi consistency using expected-count comparisons and second moments. [Legried, arXiv:2309.01663](https://arxiv.org/abs/2309.01663), asks for the further analysis and inverse problem. [CASTLES-Pro (2025)](https://doi.org/10.1093/gbe/evaf200) estimates substitution branch lengths using gene-tree branch lengths, a different observation model.

This is an AI-assisted, self-assessed research draft. The claimed contribution is the evaluated pooled spectrum, exact ancestral obstruction, and count-law-to-time inverse chain. No independent human review, source-author endorsement, publication, Palomar submission, or acceptance is claimed. See `VERIFICATION.md` for the exact checks performed.
