# Exact reconstruction of efficient quartet systems

**Question:** `davidson2018.1`, the EQS alternative in Davidson et al., Question 1 (2018).

**Result:** a deterministic exact front end for QMC. Repeatedly merge any pair that no current quartet separates, identify its labels, discard repeated-label records, and expand the merge history. Every selection order recovers the generating binary tree from its efficient quartet system (EQS).

The theorem holds for the larger **path-covering** class: all records are displayed by the tree and each path between two distinct internal vertices has a distinguishing record. The proof also shows that arbitrary quotients by pendant subtree fibers preserve this property. No internal vertices, original tree, or EQS representative choices are supplied to the algorithm.

## Weighted error guarantee

The optional robust mode repeatedly selects a pair with **minimum weighted good support**. It exactly recovers the hidden tree if correct observed weight on every internal path is at least `λ`, while erroneous weight across each true vertex is at most `ε < λ`. The latter condition counts records whose true branch distribution is `1,1,2` and whose two singly occurring leaves are placed on opposite observed quartet sides. The proof shows that both bounds survive every pendant quotient; the algorithm does not need the hidden tree, error labels or constants.

A clean path-covering subsystem plus arbitrary contamination of total weight less than `λ` satisfies this condition. Deletions of total weight `d` and insertions of total weight `e` are allowed whenever `d + e < λ₀`, where `λ₀` is original coverage; substitutions of total weight `e` therefore satisfy `2e < λ₀`. The local theorem can be much stronger: the supplied six-taxon example has coverage `1`, local pollution `3/4`, and total erroneous weight `3/2`, yet is recovered exactly.

The strict gap is necessary for a uniform guarantee: equal weights on `01|23` and `02|13` allow a minimum-support run to return the wrong tree. A single unit-weight EQS has coverage `1`, so the global bound alone does not tolerate an entire adversarial unit-weight error. Redundant or confidence-weighted observations give nonzero error budgets; the theorem is deterministic and makes no stochastic claim about gene-tree estimation.

## What is proved

- Zero multiplicity in QMC's good-edge graph is equivalent to being a true cherry on path-covering input.
- Path coverage and quartet display survive pendant subtree quotients.
- The resulting decoder terminates and reconstructs the entire split family, under every zero-pair order.
- Union by original cluster size gives at most `4m floor(log₂ n)` record moves. The algorithm takes `O(n² + m log n)` operations and `O(n² + m)` words with constant-time direct-address incidence operations; the Python implementation uses sets with their usual expected hashing bounds.
- Minimum weighted support recovers every tree under the local vertex-pollution margin, for every tie order, with exact deletion/insertion corollaries and a sharp equality counterexample.
- If the initial zero-good criterion certifies every noncherry, `choose(n,2) ≤ 4m + c(T)` and `2c(T) ≤ n`, hence `n(n−2) ≤ 8m`.

This answers the EQS alternative, not the separate linear-size definitive-encoding alternative. The last bound restricts this arbitrary-choice local criterion; it is not a lower bound for every quartet reconstruction algorithm.

## Files

| File | Purpose |
|---|---|
| [docs/paper.pdf](docs/paper.pdf) and [docs/paper.tex](docs/paper.tex) | Draft paper, complete definitions and proofs |
| [decoder.py](decoder.py) | Runnable standard-library Python decoder and original-record validator |
| [robust_decoder.py](robust_decoder.py) | Exact rational weighted mode with indexed heap and observed disagreement report |
| [checks/verify_robust.py](checks/verify_robust.py) | Noisy recovery, direct vertex-pollution and full-recomputation checks |
| [checks/verify.py](checks/verify.py) | Independent literal-tree checks, including quotient invariants |
| [lean/EQSCherry](lean/EQSCherry) | Complete Lean proof scripts |
| [lean/palomar/EQSCherry](lean/palomar/EQSCherry) | Independent Challenge, Solution, Comparator config, metadata |
| [VERIFICATION.md](VERIFICATION.md) | Checks performed and exact uncompiled status |
| [RESEARCH.md](RESEARCH.md) | Selection, primary sources, novelty screen and parked routes |
| [SUBMISSION.md](SUBMISSION.md) | Reproduction and Palomar checking instructions |

## Run

Python 3.10 or newer is sufficient; no third-party packages are needed.

```sh
python decoder.py examples/six_taxa.json
python robust_decoder.py examples/noisy_six_taxa.json
python checks/verify_robust.py
python checks/verify.py
python checks/deep_output.py
python lean/scripts/sync_challenge_defs.py --check
python lean/scripts/check_package.py
```

Taxa are integers `0..n-1`, and each input record `[a,b,c,d]` means `ab|cd`. Repeated records are allowed. Every returned candidate is checked against all original records. On failure the caller can run its usual QMC routine on the original input; the package supplies the exact front end, not a QMC implementation. A returned candidate satisfies every input record, so it maximizes every positive-weight quartet score.

The robust API is `decode_weighted(n, quartets, weights=None, reverse_ties=False)`. It accepts nonnegative integers, `Fraction` values, or rational strings, and reports the returned tree's disagreement weight. It returns a candidate even when contaminated records disagree; the report does not certify that the hidden-tree assumptions hold. Its indexed heap gives `O((n² + m log n) log n)` unit arithmetic operations and `O(n² + m)` storage, with additional rational numerator/denominator bit costs and expected Python set-operation bounds.

For unrestricted input the original exact decoder may reject a compatible but insufficiently covered system. No statistical guarantee for heterogeneous or estimated gene-tree mixtures is claimed.

## Proof status

The Lean/Mathlib project is pinned to `v4.37.0-rc1`. The Challenge imports only Mathlib and contains 40 intentional statement holes. The proof library and Solution contain no admissions or custom axioms. The Challenge definitions are copied byte-for-byte from the library, and target headers are checked for equality.

**Lean was not compiled.** Internal AI reviewers checked the mathematics, statement fidelity, proof sources and selected APIs against the pinned Mathlib source. Elaboration, kernel replay, runtime axiom audit, Comparator and NanoDa are pending. This is a reviewed proof-script draft, not a claim of kernel verification or Palomar acceptance. The graph/split representation is standard background; the paper and formalization use the same finite side-family definitions. The Lean cost result covers the doubling and summation inequalities, while the data-structure charging argument is given in the paper.

The manuscript and proof drafts were produced with AI assistance under the maintainer's direction. No human expert endorsement is claimed. License: repository Apache-2.0.
