# Exact reconstruction of efficient quartet systems

**Question:** `davidson2018.1`, the EQS alternative in Davidson et al., Question 1 (2018).

**Result:** a deterministic exact front end for QMC. Repeatedly merge any pair that no current quartet separates, identify its labels, discard repeated-label records, and expand the merge history. Every selection order recovers the generating binary tree from its efficient quartet system (EQS).

The theorem holds for the larger **path-covering** class: all records are displayed by the tree and each path between two distinct internal vertices has a distinguishing record. The proof also shows that arbitrary quotients by pendant subtree fibers preserve this property. No internal vertices, original tree, or EQS representative choices are supplied to the algorithm.

## What is proved

- Zero multiplicity in QMC's good-edge graph is equivalent to being a true cherry on path-covering input.
- Path coverage and quartet display survive pendant subtree quotients.
- The resulting decoder terminates and reconstructs the entire split family, under every zero-pair order.
- Union by original cluster size gives at most `4m floor(log₂ n)` record moves. The algorithm takes `O(n² + m log n)` operations and `O(n² + m)` words with constant-time direct-address incidence operations; the Python implementation uses sets with their usual expected hashing bounds.
- If the initial zero-good criterion certifies every noncherry, `choose(n,2) ≤ 4m + c(T)` and `2c(T) ≤ n`, hence `n(n−2) ≤ 8m`.

This answers the EQS alternative, not the separate linear-size definitive-encoding alternative. The last bound restricts this arbitrary-choice local criterion; it is not a lower bound for every quartet reconstruction algorithm.

## Files

| File | Purpose |
|---|---|
| [docs/paper.pdf](docs/paper.pdf) and [docs/paper.tex](docs/paper.tex) | Draft paper, complete definitions and proofs |
| [decoder.py](decoder.py) | Runnable standard-library Python decoder and original-record validator |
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
python checks/verify.py
python checks/deep_output.py
python lean/scripts/sync_challenge_defs.py --check
python lean/scripts/check_package.py
```

Taxa are integers `0..n-1`, and each input record `[a,b,c,d]` means `ab|cd`. Repeated records are allowed. Every returned candidate is checked against all original records. On failure the caller can run its usual QMC routine on the original input; the package supplies the exact front end, not a QMC implementation. A returned candidate satisfies every input record, so it maximizes every positive-weight quartet score.

For unrestricted input the decoder may reject a compatible but insufficiently covered system. No statistical guarantee for heterogeneous or estimated gene-tree mixtures is claimed.

## Proof status

The Lean/Mathlib project is pinned to `v4.37.0-rc1`. The Challenge imports only Mathlib and contains 23 intentional statement holes. The proof library and Solution contain no admissions or custom axioms. The Challenge definitions are copied byte-for-byte from the library, and target headers are checked for equality.

**Lean was not compiled.** Internal AI reviewers checked the mathematics, statement fidelity, proof sources and selected APIs against the pinned Mathlib source. Elaboration, kernel replay, runtime axiom audit, Comparator and NanoDa are pending. This is a reviewed proof-script draft, not a claim of kernel verification or Palomar acceptance. The graph/split representation is standard background; the paper and formalization use the same finite side-family definitions. The Lean cost result covers the doubling and summation inequalities, while the data-structure charging argument is given in the paper.

The manuscript and proof drafts were produced with AI assistance under the maintainer's direction. No human expert endorsement is claimed. License: repository Apache-2.0.
