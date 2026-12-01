# Partial: certified profile selection for WITCH-NG

**Question:** `witch-ng.2` — reduce the number of query–HMM comparisons in WITCH-NG, for example using UPP2, and evaluate the speed benefit.

**Status: Partial.** The main result is a concrete limitation of the suggested greedy search. It is accompanied by an exact rational selection prototype and a sufficient certificate for a restricted scorer. Production HMMER integration and biological benchmarking remain open.

## Results

1. **A strict failure with actual nested training rows.** Seven ungapped DNA profiles, fitted with add-one smoothing, make both UPP2-style Hierarchical and EarlyStop select the root although a hidden child is uniquely optimal. For query `(AC)^t`, `t ≥ 3`, the returned/optimal adjusted-score ratio is exactly `4 (1677/3136)^t`.
2. **Every fixed k, including ten.** A recursive replication constructs `k` unvisited leaf models. For any positive integer `R`, a query with `t ≥ 6kR` repeated motifs makes every visited score less than each hidden score divided by `R`. The Lean draft includes the recursive training tree, actual greedy/EarlyStop traces, and a proof that every positive `k` has a binary-tree realization.
3. **An exact selection certificate.** Componentwise envelopes bound any finite nonnegative path sum. A best-first search with optimistic score/identifier bounds returns exact top-k candidates, including ties. The executable prototype uses exact rational Forward scores for finite-state automata with a common padded state space and no silent transitions.
4. **The WITCH normalization cancels.** Once the selected models are fixed, the common positive normalization denominator can be omitted without changing the mathematical consensus optimum, including the implementation's nongap-column multiplicities.

Exact HMM model search is **already addressed in the literature**: SPIRAL (Fujiwara et al., KDD 2008; extended TKDD 2009) gives exact best-state-path model search and discusses top-k queries. Generic branch-and-bound is not claimed as a new result here. The intended contribution is the explicit nested-training failure family, its fixed-k strengthening, and a precise account of which certificates apply to WITCH's objective. See [the literature audit](docs/LITERATURE.md).

## Scope

The counterexample has strictly positive DNA **emissions**, but its profiles are ungapped single-path models. It does not reproduce default `hmmbuild` training. The returned scores need not predict biological alignment error.

WITCH-NG reads HMMER's final sequence bit score. That score includes corrections and domain reconstruction beyond raw Forward probability. The envelope theorem does not automatically bound that final score. This package therefore does not claim a certified replacement for WITCH-NG's production query–HMM search.

## Deliverables

| File | Purpose |
| --- | --- |
| [docs/paper.pdf](docs/paper.pdf), [source](docs/paper.tex) | Self-contained draft paper with proofs and explicit remaining work |
| [docs/THEOREM_MAP.md](docs/THEOREM_MAP.md) | Exact mapping of all numbered statements to 20 Lean targets |
| [lean/CertifiedSelection/Defs.lean](lean/CertifiedSelection/Defs.lean) | Finite path scorer, ranking certificate, training rows and search traces |
| [lean/CertifiedSelection/Main.lean](lean/CertifiedSelection/Main.lean) | Proof-bearing Lean draft; no `sorry`, `admit`, or new axioms |
| [checks/selector.py](checks/selector.py) | Exact rational best-first selector and explicit seven-model example |
| [checks/verify.py](checks/verify.py), [results](checks/results.json) | Independent path enumeration, exhaustive rankings, training and normalization checks |
| [SUBMISSION.md](SUBMISSION.md) | Palomar package instructions and honest verification status |

The Lean source was mathematically reviewed by multiple agents and statically audited. **Lean was not compiled**, as requested. No kernel verification or full Python/Rust program verification is claimed.

## Reproduce executable checks

```sh
python3 checks/verify.py
python3 checks/selector.py
python3 checks/static_audit.py
```

The recorded run passed 120 independent Forward/path-enumeration comparisons, 232 exact top-k checks, 322 envelope checks, 91 training-formula checks, 26 seven-node search checks, ten fixed-k search checks, and 208 normalization checks. For `k=10`, the explicit example has 79 candidate profiles and a 120-nucleotide query.

On a synthetic collection of 1,024 separated positive-emission profiles, the selector used 21 Forward evaluations for top-1 and 93 for top-10, against 1,024 exhaustive evaluations. Index construction is extra reusable work. A second construction required all 31 nodes for 16 profiles, so no universal speed improvement is asserted. These are operation-count examples, not a WITCH-NG benchmark.

## What remains open

Derive certified bounds for the exact final HMMER score used by WITCH-NG, implement a compatible candidate index for profiles with differing match-state layouts, and measure end-to-end speed and alignment quality on the original authors' datasets. Those steps are needed to complete `witch-ng.2`.

## Submission archive and coordinating audit

[palomar-submission.zip](palomar-submission.zip) contains the complete prepared
source package, with [payload hashes](MANIFEST.sha256) and an
[archive hash](PALOMAR.sha256). [REVIEW.md](REVIEW.md) records the coordinating
and independent review; [SELECTION.md](SELECTION.md) records the repository
screen and prior-work exclusions. No external submission was made.
