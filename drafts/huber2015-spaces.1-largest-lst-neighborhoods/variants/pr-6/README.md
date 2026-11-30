# The largest LST neighborhoods of level-1 networks

For every `n ≥ 4`, the largest number of distinct local-subnetwork-transfer
(LST) neighbors of an unrooted binary level-1 phylogenetic network is

`4n − 10 − floor((n + 1) / 7)`.

Equality holds precisely when every cycle has length four or five, no edge
joins two different cycles, and there are `floor((n + 1) / 7)` interior
vertices outside the cycles. The construction works for every number of taxa.
This answers `huber2015-spaces.1`, the maximum-neighborhood question in
[Huber, Linz, Moulton and Wu, Remark 1](https://doi.org/10.1007/s00285-015-0899-7).

## Result and strengthening

The [paper](docs/paper.pdf) and [LaTeX source](docs/paper.tex) give a complete
proof. Besides the maximum and all equality cases, the paper proves:

* A maximizing network has at most six four-cycles. All other cycles are pentagons.
* If its neighborhood is within `h` of the maximum, then
  `9 b₃ + b₄ + 13 E + 11 ℓ ≤ 7h + rₙ ≤ 7h + 6`, where
  `rₙ = 7 floor((n+1)/7)+5−n` and `E` is the sum of
  `cycle length − 5` over long cycles, and `ℓ` counts links between cycles.
* An extremizer satisfies `b₄ + 3(2t + 1 − b) = 7t + 5 − n`, giving at
  most three possible numerical cycle-count profiles at each order.
* Seven small seeds and a constant-size extension construct an extremizer
  for every `n ≥ 4` in linear many graph operations.

## Exact formalization scope

The Lean type `Cactus` represents actual blob trees: a leaf, a trivalent tree
vertex, or a cycle with an explicitly supplied subtree at every child port.
Expanding the cycles and attaching a distinguished root leaf produces the
unrooted level-1 network. Conversely, contracting the cycles of such a network
and rooting at a leaf gives this representation. Arbitrary taxa labels and
cyclic orders are allowed; they do not affect these counts.

The formalization proves the entire new extremal argument for the published
neighborhood-count objective on this type, including all-order realizability.
It does **not** formalize the original graph-theoretic LST moves or their
isomorphism quotient. The graph-to-code correspondence is explained in the
paper, and the equality of `lstScore` with the neighborhood cardinality is
[Huber et al., Theorem 3](https://ueaeprints.uea.ac.uk/id/eprint/54718/1/NNI_Network_JMB_rev.pdf).
These are explicit interpretation boundaries, not hidden Lean assumptions.

| Paper result | Lean declarations |
| --- | --- |
| Leaf budget and link bound | `leaf_balance`, `cycle_bound_rooted`, `cycle_bound` |
| Deficit identity and obstruction bound | `score_deficit`, `deficit_bound`, `deficit_gap_identity` |
| Sharp upper bound and equality criterion | `score_le_maximum`, `score_eq_maximum_iff` |
| All-order construction and maximum | `canonical_stats`, `maximum_attained`, `largest_lst_score` |
| Stability and cycle-count classification | `near_maximum_obstructions_sharp`, `residue_le_six`, `extremal_square_bound`, `extremal_residue`, `extremal_cycle_profiles` |
| Seven-leaf extension and seeds | `grow_stats`, `growTimes_stats`, `seed_stats` |

## Verification

Lean and Mathlib are pinned to `v4.37.0-rc1`.

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/sync_challenge_defs.py --check
lake env lake comparator --config=palomar/LSTExtremum/comparator.json
cd ..
python3 checks/verify.py
```

The challenge has five intentional theorem holes; the library and solution
have none. The axiom audit must show only the standard Lean axioms
`propext`, `Quot.sound`, and `Classical.choice`.

The independent Python check uses only the standard library. It constructs
explicit graphs for `n = 4,...,100`, checks connectivity, cubic degrees,
disjoint cycles, and all equality conditions. It enumerates and deduplicates
actual LST neighbors for the canonical graphs with `n = 4,...,18` and for
100 seeded general cactus graphs. This check passed; the corresponding
canonical neighborhood sizes start `6, 10, 13, 17, 21, 25, 29, 33, 37, 40`.

## Palomar package

Project path: `huber2015-spaces.1-largest-lst-neighborhoods/lean`.
The [Challenge](lean/palomar/LSTExtremum/Challenge.lean) imports only Mathlib
modules and repeats the library definitions exactly.
The [Solution](lean/palomar/LSTExtremum/Solution.lean) proves its five targets.
[Metadata](lean/palomar/LSTExtremum/formalization.yaml) records the scope and
the interpretation boundaries, and
[comparator.json](lean/palomar/LSTExtremum/comparator.json) enables kernel and
NanoDa comparison. No external submission has been made.

## Credits and review

The-Anh Vu-Le directed the work. OpenAI Codex developed the proof, formalization,
manuscript and checks; a separate agent independently verified the extremal
algebra. No human peer review is claimed. Licensed under Apache-2.0.

## Verification evidence

The complete Lean build, axiom audit, statement checks, sandboxed Comparator, NanoDa, and independent checks passed. See [VERIFICATION.md](VERIFICATION.md) for the exact commit, CI evidence, and scope.
