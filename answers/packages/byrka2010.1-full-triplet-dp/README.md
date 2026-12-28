# Exact full-triplet optimization through finite generator states

**Verification, 29 November 2026.** The pinned Lean build, axiom audit and sandboxed Comparator passed. The draft notes below record the original review.

**Question:** `byrka2010.1`; closely related to `vaniersel2009.7`.

**Result:** an exact algorithm for the maximum number of full-set rooted triplets displayed by a binary network of fixed level, together with an attaining network. For level 2, the algorithm computes all optima through `N` in **O(N⁸) integer arithmetic operations** and **O(N²) stored words**. The generic bound is **Oₖ(N^(5k−2) + N³)** for every fixed level `k ≥ 1`.

**Status:** complete mathematical and source-reviewed **Lean proof draft**, with no compilation requested or performed. The finite-size algorithm is the contribution. The limiting optimal fraction and a closed description of the optimal topology remain open. This package does not claim a new exact optimizer for arbitrary labelled triplet input.

## Why the state space becomes finite

An edge side of a network generator can contain an arbitrarily long ordered chain of attached subnetworks. If their sizes are `a₁,…,a_q`, write `S = Σaᵢ` and `P = Σᵢ<ⱼ aᵢaⱼ`. Subtract one baseline triplet for every three leaves. Every additional triplet either belongs entirely to one child network or uses three distinct child attachments.

Once the totals on the other sides are fixed, a side's entire contribution is

`Σᵢ E(aᵢ) + B P`,

where `E(a)` is the optimal excess at size `a`, and `B` is an integer determined by the generator and the other side totals. The exact side recurrence is

```text
H(0, B) = 0
H(s, B) = max over 1 ≤ a ≤ s of
          E(a) + H(s − a, B) + B a(s − a).
```

Thus the algorithm searches side totals, with arbitrary chains already optimized by `H`. The five standard level-at-most-two generators have at most eight sides. Every total-size vector is visited only at its own leaf total, so the all-sizes bound is O(N⁸), with no extra unrestricted N factor.

The implementation enforces positive terminal attachments, subdivision of at least one arc in every parallel pair, and strictly smaller child sizes. It computes `E(n)` before `H(n, ·)`, and `E(n)` reads only smaller side sizes. Backpointers reconstruct a literal simple binary directed network.

## Formal scope

The five numbered manuscript statements have **22 exact Challenge/Solution targets**:

| Manuscript claim | Formal content |
|---|---|
| Theorem 1 | Binomial allocation identities, the compositional triplet count, separation of side contributions, side-pair moments and invariance under side reordering |
| Theorem 2 | Exact positive-composition enumeration, side-DP upper bounds and attainment, recurrence, independent optimization and strictly smaller children |
| Theorem 3 | Bellman equation and an attained maximum at every size for every finite strictly decreasing recipe family |
| Proposition 4 | Integer coefficient bounds, generator degree balance and explicit polynomial bounds on size vectors and side transitions |
| Proposition 5 | Literal probe graph degrees/acyclic orders/switchings and all five exact coefficient tables |

The general graph-to-generator correspondence is standard cited background. The paper explains how graph triplets map to the represented allocation count. The Lean proofs establish that count and its optimization **in the representation**, and certify the concrete probes. They do not build an arbitrary-graph theory or formally prove the general graph correspondence. No such correspondence is inserted as an axiom.

The Python implementation is independently checked reference code, not extracted from Lean. Its direct graph checker enumerates parent switchings and descendant masks; it does not use the DP objective to count displayed triplets.

## Executable algorithm

Standard Python library only:

```sh
python3 checks/triplet_dp.py 12 --network
python3 checks/triplet_dp.py 20
python3 checks/triplet_dp.py 20 --level 1
```

The output contains all optimal full-set counts up to the requested size. `--network` also outputs the attaining network's literal vertex/arc/leaf lists, verifies binary degrees and biconnected-component level, and directly counts its displayed triplets. The optional direct switching count is a validation step that can be exponential in the total number of reticulations; it is outside the dynamic-programming runtime bound.

The level-2 implementation reports:

| n | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum triplets | 3 | 10 | 23 | 43 | 73 | 116 | 170 | 241 | 329 | 435 |

The count at 20 leaves is **2,178** of the 3,420 full-set triplets. The polynomial degree remains substantial: this is an exact structural algorithm and reference implementation, not a claim of fast performance for large taxon sets.

## Checks actually run

```sh
python3 checks/verify.py
python3 lean/scripts/review_source.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The exact checker passed:

- Independent enumeration of all **4** level-2 generator cores.
- **5,757** probe-position multiplicity comparisons.
- **3,471,395** compressed size vectors evaluated through 20 leaves.
- **20** attaining literal graphs directly scored and checked for level and binary degrees.
- **1,282** uncompressed literal candidate graphs exhaustively checked through 5 leaves.
- **20** comparisons against the published exact level-1 recurrence.
- **117** exhaustive side-DP comparisons.

Results are saved in `checks/verification.json`. Static checks confirmed **22 exact target headers**, identical copied definitions, and no proof holes or custom axioms in the library or Solution. Metadata passed the official v0.4 JSON schema.

**Not run:** Lean compilation/elaboration, kernel axiom audit, Comparator, NanoDa, or external Palomar submission. The optional `lean/scripts/verify_lean.sh` is prepared for a later replay. Its dependency/cache/build commands have not been executed.

## Submission package

The directory follows `fischer2025-perfect.3-fixing-taxon-extremum`:

- `docs/paper.tex`: full draft and complete coefficient tables; rendered PDF supplied by the parent integration workflow.
- `lean/FullTripletDP/`: shared definitions and complete proof drafts.
- `lean/palomar/FullTripletDP/Challenge.lean`: imports only Mathlib, with literally copied definitions and intentional challenge holes.
- `lean/palomar/FullTripletDP/Solution.lean`: repeats every target header and supplies the library proofs.
- `comparator.json`: all targets, standard permitted dependencies and NanoDa enabled for future replay.
- `formalization.yaml`: v0.4 metadata, source attribution, alignment and explicit validation boundaries.
- `lean/scripts/`: exact-header/definition checks, a future axiom audit and replay script.

Pins match the reference: Lean **v4.37.0-rc1**, Mathlib **31ce06eaadf4a200c0e1407c5f10953cf606b8f8**.

## Sources and remaining question

[Byrka–Gawrychowski–Huber–Kelk (2010)](https://doi.org/10.1016/j.jda.2009.01.004) supplies the original question and the existing relabelling theorem. [Its author preprint](https://arxiv.org/abs/0710.3258) gives the published 0.61 construction and exact level-1 recurrence.

[Van Iersel et al. (2009)](https://doi.org/10.1109/TCBB.2009.22) supplies the standard generator framework. The generator description, occupancy condition, Lemma 6 and Appendix Lemma 13 cited in the draft follow the [earlier four-author preprint](https://arxiv.org/abs/0707.2890).

The remaining problem is the exact limiting guaranteed fraction and a closed, possibly simpler normal form for the maximizing topology. The finite optimizer can supply data and certificates for investigating those questions. See `research-audit.md` for selection and scope notes.
