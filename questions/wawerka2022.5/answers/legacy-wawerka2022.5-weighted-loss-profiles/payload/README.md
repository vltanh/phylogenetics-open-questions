# Weighted loss certificates and duplication–loss profiles

**Question:** `wawerka2022.5` — extend conflict resolution to duplication and loss.
**Status: Partial.** The new mathematical and Lean claims use explicitly tagged finite unfoldings. The network implementation and its graph representation are separately identified, independently checked derivations.

The package proves two structural facts about recursive LCA embeddings:

- A certificate whose direct and bypass requirements agree with a switching contracts with **exactly the same duplication and loss counts**.
- An exact-root embedding of a contracted switching lifts with **the same duplication count and no greater relaxed loss**.

These are constructive structural proofs. The formalization does not assume a theorem saying that a supplied profile or switching correspondence is correct.

It also derives the actual local recurrence and proves that keeping minimum loss at each duplication count commutes with union and convolution. A gene with `m` leaves has at most `m` profile vectors. The total convolution work identity is

`2 × Σ_internal_vertices(left_leaf_count × right_leaf_count) + m = m²`.

The companion conflict-driven network solver returns a D/L Pareto frontier and a displayed tree attaining each vector. Its proposed arithmetic bound is `O(2^r |N| m²)` for `r` reticulations; the graph-to-unfolding and operational implementation refinements are **outside the supplied Lean scope**. This does not improve the known exponential dependence on `r`.

## What was already known

The journal paper already gives duplication-only conflict resolution, answering that portion of the earlier `wawerka2021.5` question ([Wawerka et al., 2022](https://doi.org/10.1186/s13015-022-00218-8)). An exact weighted duplication–loss switching algorithm predates it ([To and Scornavacca, 2015](https://doi.org/10.1186/1471-2164-16-S10-S6)). Reconciliation Pareto profiles and cost-space analysis are also prior work ([Libeskind-Hadas et al., 2014](https://doi.org/10.1093/bioinformatics/btu289)).

The contribution is the explicit weighted certificate/profile extension and its constructive proof in the stated model. Neither Pareto profiles nor the first exact weighted network solver is claimed as new. See [SOURCE_AUDIT.md](SOURCE_AUDIT.md) and the repository-selection audit under `docs/`.

## Cost convention and ties

Loss is counted below the gene-root image, with no extra stem loss. Repeated gene labels and missing host species are permitted. For the source's **signed** deep-coalescence formula,

`L = DC + 2D`, and `αD + βL = βDC + (α + 2β)D`.

Natural-number subtraction is not used for the signed identity. The solver works directly with nonnegative local loss contributions.

The profile retains an optimal representative for every `α, β ≥ 0`, including either zero endpoint. It does not enumerate all tied trees or retain every tied vector when one of the weights is zero.

## A concrete tradeoff

The included JSON example has all host species represented and repeated gene labels. Its frontier is:

| Duplications | Losses | Displayed species tree |
|---:|---:|---|
| 5 | 12 | `(a,((b,c),d))` |
| 6 | 11 | `(a,((b,d),c))` |

The vectors tie when `α = β`, so one fixed scalar run cannot describe all cost preferences. The [companion implementation notes](docs/implementation-notes.pdf) also give a one-reticulation family with frontier `{(2,8),(1,2h+3)}` for `h ≥ 3`, with a separately identified hand derivation and executable checks.

## Run the solver and checks

Only Python's standard library is needed.

```sh
python3 checks/run.py checks/example.json
python3 checks/verify.py
python3 checks/check_sources.py
```

`checks/run.py` accepts JSON containing a rooted binary tree-child network, one binary gene tree, and optional exact-rational cost pairs. It returns the Pareto frontier, an attaining displayed tree for each vector, and optimum representatives for the requested weights. See [checks/example.json](checks/example.json) and [checks/example-output.json](checks/example-output.json).

The independent checks compare against both full switching enumeration with literal LCA losses and full unfolded leaf assignments with prefix LCAs. They cover 584 instances, 1,432 switchings, 571 literal-scenario instances, 4,088 weight queries, and 11 cases with multiple Pareto vectors. Every returned tree is independently rescored.

## Paper and formalization

[docs/paper.tex](docs/paper.tex) is the manuscript source; [docs/paper.pdf](docs/paper.pdf) is its rendered version. All mathematical theorem claims have exact counterparts in the source-reviewed Lean draft. The separate [implementation notes](docs/implementation-notes.pdf) document graph transfer, runtime and hand examples outside that formal scope.

| Paper result | Lean source |
|---|---|
| Signed event identity | `Profiles.event_sum_loss_identity`, `Profiles.event_weighted_identity` |
| Root survival and exact regular contraction | `Certificates.lean` |
| Constructive lower lift | `Lifting.lean` |
| Local semantic recurrences, profile reduction and work bounds | `Profiles.lean` |

The canonical definitions are in `lean/WeightedLoss/Defs.lean`. The Challenge copies them exactly and imports only Mathlib. The Solution restates the 19 target signatures and proves them from the library. All Lean files use the public module format.

**Lean compilation was not performed.** These are mathematically and source-reviewed drafts, not kernel-verified proofs. Comparator, NanoDa, runtime axiom inspection, external submission, and human specialist review remain unperformed. See [VERIFICATION.md](VERIFICATION.md).

## Submission layout

The layout follows `fischer2025-perfect.3-fixing-taxon-extremum`: manuscript, pinned Lean project, independent Challenge/Solution, comparator configuration, v0.4 metadata, audit source, and reproducible checks. See [SUBMISSION.md](SUBMISSION.md) for the concrete project and configuration paths.

## Credits and license

The maintainer directed the problem selection. OpenAI Codex prepared the research, proofs, programs, and manuscript; no human mathematical review is claimed. Apache-2.0, following the repository license.
