# Positional information and overlap-aware phylo-k-mer chaining

**Status: Partial — source-reviewed Lean draft, uncompiled.**

Question [`rappas.3`](https://doi.org/10.1093/bioinformatics/btz068) asks whether
retaining the reference positions of phylo-k-mers can improve placement on longer
reads. This package now proves a strict conditional accuracy separation on one
finite evolutionary tree, alongside a precise position-aware objective and an
exact certifying optimizer. General biological accuracy remains open.

## Results

- **One finite tree, both ghost types, every k.** On a symmetric three-tip
  Jukes–Cantor tree, two candidate branches have identical complete phylo-k-mer
  databases after maximizing over all positions and both midpoint/pendant
  ghosts. The posterior matrices are jointly derived from the same literal tree.
- **Strict accuracy improvement for arbitrarily long reads.** In an explicit
  two-candidate, full-length ungapped conditional read model, a fixed or
  read-independent randomized tie rule with rational mixing probability has error `1/2`. The full positional
  Bayes rule has exact error `1401/3872` (about `0.362`) for one informative
  pair and error at most `(1024/1089)^m / 2` for `m` pairs. The bound is strict
  below `1/2` for every positive `m`. This Bayes rule is separate from the
  anchor optimizer; unknown offsets, indels and broad empirical gains remain open.
- **Literal overlap semantics.** For a fixed ghost-node profile, anchors may be
  disjoint in both coordinates or overlap on the same diagonal. Their union is
  ordered, and each mapped site contributes its gain exactly once. Gains may
  have either sign.
- **Exact optimization and certificates.** A finite predecessor recurrence
  attains the global optimum, including the empty chain. A table of upper
  bounds and attaining predecessor paths independently certifies the answer.
- **An obstruction for every `k ≥ 1`.** The positive normalized profiles centred
  at `A^k C A^(k−1)` and `A^(k−1) C A^k` give the preferred base probability `1/2`
  and each other base `1/6`. Their complete max-over-position scores agree for
  every possible k-mer. Yet a query equal to the first preferred-base string
  has a full ordered matching only to that first string. Thus no decoder using
  only that summary can recover even this full-collinearity predicate.

Chaining, k-spectrum ambiguity, Bayes decisions and affinity bounds are classical.
The contribution claimed here is their explicit connection to the RAPPAS source
model, including a simultaneous finite-tree realization, a strict conditional
accuracy separation, the overlap-safe optimizer, and the matching proof draft.
The search record is in [SOURCE_AUDIT.md](SOURCE_AUDIT.md). Parallel placement and
informative filtering requested in `rappas.1`/`rappas.5` already have published
follow-up in [IPK/EPIK](https://doi.org/10.1093/bioinformatics/btad692).

## Paper and formal correspondence

The [paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex) contain the
complete definitions, arguments, limitations, and theorem map. Every numbered
result has a matching Lean statement and source proof.

| Paper | Lean targets in `Collinear` |
|---|---|
| Lemma 1: fresh sites and ordered union | `fresh_after`, `fresh_union`, `chain_ordered` |
| Theorem 2: no overlap double counting | `chain_score_is_union` |
| Theorem 3: attained exact optimum | `chain_le_dp`, `dp_attained`, `optimum_exact` |
| Theorem 4: independent certificate | `certified_table_exact` |
| Proposition 5: valid profile rows and indices | `emit_pos`, `emit_sum`, `window_in_bounds` |
| Lemma 6: cyclic window permutation | `shifted_window`, `boundary_window` |
| Theorem 7: identical complete databases | `same_database`, `same_database_vector` |
| Theorem 8: no database-only positional decoder | `full_collinear_self`, `no_full_collinear_shift`, `no_database_decoder` |
| Theorem 9: finite-tree posterior certificate | `JC.joint_stochastic`, `JC.joint_leaf_marginal`, `JC.joint_midpoint_marginal`, `JC.posterior_background`, `JC.posterior_X`, `JC.posterior_Y`, normalization/positivity identities |
| Theorem 10: complete two-ghost databases agree | `JC.window_coordinates`, `JC.block_window_swap`, `JC.both_ghost_databases_equal`, `JC.any_vote_aggregation_ties`, paired-window helpers |
| Proposition 11: finite Bayes rule and common factors | `JC.bayes_le_decision`, `JC.bayes_decision_attains`, `JC.constant_decision_risk`, `JC.common_factor_risk`, `JC.full_read_risk`, mass identities |
| Theorem 12: exact one-pair accuracy gain | `JC.pair_bayes_risk`, `JC.pair_strict_gain`, `JC.full_read_one_pair_risk`, `JC.tied_vote_risk`, `JC.independent_tie_risk` |
| Theorem 13: repeated-block finite risk bound | `JC.budget_certificate`, `JC.repeated_risk_bound`, `JC.full_read_risk_bound`, `JC.full_read_strict_gain`, envelope identities |

The independent [Challenge](lean/palomar/Collinear/Challenge.lean) imports only
Mathlib and contains four copied definition blocks and 68 intentional proof holes.
The [Solution](lean/palomar/Collinear/Solution.lean) restates the same signatures
and proves them from the local library. The canonical proofs and Solution have
no admissions, custom axioms or `native_decide`.

**Verification distinction:** the statements, arguments and relevant Mathlib
source APIs were reviewed. Lean elaboration, kernel checking, runtime axiom
inspection, Comparator and NanoDa have not been run. The metadata and static
interface checks do not substitute for those steps.

## Executable

`src/collinear.py` implements exact rational chaining with a Fenwick sweep for
disjoint predecessors and per-diagonal heaps/potentials for overlaps. For `H`
anchors it uses `O(H log(H+1) + Hk)` arithmetic operations, including a simple
output reconstruction, and `O(H)` internal state plus the returned union of sites.
The independent certificate checker is deliberately slower. Bit costs depend on
the rational gains. The Python refinement and operation count are outside the
formal target scope.

```sh
python3 src/collinear.py < src/example.json
```

The example has two overlapping length-two anchors. It returns score `3`, the
two-anchor traceback, three distinct mapped sites, and a checked certificate.
Adding the two raw anchor scores would incorrectly give `4`.

The library function `profile_anchors(query, profile, k, threshold)` is a
transparent adapter from rational independent-column probabilities. It retains
every query/reference start pair whose word probability exceeds the threshold.
It enumerates these pairs directly; it is not a production replacement for
IPK's index. A future index should supply the same list while retaining reference
positions and ghost identities. The optimizer is exact for supplied rational
gains. If these approximate logarithms, they define the precise objective solved.

`src/tree_model.py` separately computes the exact ghost posteriors and conditional
full-read likelihoods. Running it prints the six posterior rows, exact one-pair
risk and general rational bound. Its `bayes_error(m)` enumerator is for small
finite checks and has exponential runtime; it is not the placement algorithm.
The likelihood comparison itself uses one pass through known-position profile
rows.

## Reproduce

```sh
python3 checks/verify.py
python3 checks/verify_tree.py
python3 lean/scripts/sync_statements.py --check
latexmk -pdf -interaction=nonstopmode -halt-on-error -cd docs/paper.tex
```

The recorded finite checks cover 355 instances, 3,321 literal feasible chains,
1,364 complete word-score comparisons for `k=1..5`, and ten source-profile adapter
solves and certificate checks. They include signed rational gains, empty input,
duplicates, overlap boundaries, all-negative scores, a very large coordinate
gap, and deliberate certificate corruption. These computations do not prove the
general results; the paper gives the proofs.

The continuation checks additionally sum 65,536 literal joint-tree terms over
all 64 reference column patterns and verify 256 conditional posterior rows.
They compare 16 complete window multisets and 680 word scores, enumerate all
1,024 full five-base reads in the smallest nontrivial background example, and
check exact repeated risks through three marker pairs. The reproducible record
is [continuation/tree_verification.json](continuation/tree_verification.json).

For downstream Lean verification, with the pinned toolchain installed:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

The Palomar project path is `rappas.3-collinear-phylo-kmers/lean`. Metadata and
Comparator configuration are in `lean/palomar/Collinear/`. The package is prepared
for downstream verification and submission; no external submission or acceptance
is claimed.

## Remaining work

The continuation closes the simultaneous finite-tree realization gap and proves
strict positional Bayes gains in the specified conditional model. The original
question remains **Partial**: neither this family nor the optimizer establishes
general empirical accuracy, unknown-offset/indel robustness, unconditional
statistical consistency over random references, or calibrated uncertainty.
The conditioning alignment may become rare as its length grows. Equal branch
scores alone do not imply that every classifier inspecting the common score or
raw query fails; the chance-risk theorem explicitly concerns fixed or
read-independent tie decisions. Real-data index integration and long-read
evaluation remain substantive tasks.

The-Anh Vu-Le directed this work. OpenAI Codex agents drafted and reviewed the
mathematics, code, paper and Lean sources. No human line-by-line review is claimed.
