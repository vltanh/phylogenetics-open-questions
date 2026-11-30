# Positional information and overlap-aware phylo-k-mer chaining

**Status: Partial — source-reviewed Lean draft, uncompiled.**

Question [`rappas.3`](https://doi.org/10.1093/bioinformatics/btz068) asks whether
retaining the reference positions of phylo-k-mers can improve placement on longer
reads. This package supplies a precise position-aware objective and an exact
certifying optimizer. Biological accuracy on longer reads remains open.

## Results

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

The chaining mechanism and k-spectrum ambiguity are classical. The contribution
claimed here is their explicit connection to the RAPPAS profile/database model,
the overlap-safe formulation and implementation, and the matching proof draft.
The search record is in [SOURCE_AUDIT.md](SOURCE_AUDIT.md). Parallel placement and
informative filtering requested in `rappas.1`/`rappas.5` already have published
follow-up in [IPK/EPIK](https://doi.org/10.1093/bioinformatics/btad692).

## Paper and formal correspondence

The [six-page paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex) contain the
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

The independent [Challenge](lean/palomar/Collinear/Challenge.lean) imports only
Mathlib and contains the copied definitions and 18 intentional proof holes.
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

## Reproduce

```sh
python3 checks/verify.py
python3 lean/scripts/sync_statements.py --check
latexmk -pdf -interaction=nonstopmode -halt-on-error -cd docs/paper.tex
```

The recorded finite checks cover 355 instances, 3,321 literal feasible chains,
1,364 complete word-score comparisons for `k=1..5`, and ten source-profile adapter
solves and certificate checks. They include signed rational gains, empty input,
duplicates, overlap boundaries, all-negative scores, a very large coordinate
gap, and deliberate certificate corruption. These computations do not prove the
general results; the paper gives the proofs.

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

This solves a specified anchor optimization problem and proves summary
information loss. It does not show improved placement accuracy, statistical
consistency, calibrated uncertainty, or a biologically optimal gap model.
The all-k counterexample uses valid independent-column input profiles; it does
not establish that both profiles arise together as posteriors on a prescribed
evolutionary tree. Real-data index integration and long-read evaluation are the
next substantive tasks.

The-Anh Vu-Le directed this work. OpenAI Codex agents drafted and reviewed the
mathematics, code, paper and Lean sources. No human line-by-line review is claimed.
