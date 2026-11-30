# Verification record

## Executed

- `python3 checks/verify.py`: 11,425 exact target updates against literal raw
  products; 3,390 complete frontier partitions; 18,079 retained-score checks;
  2,560 cases with support births; 1,571 cases with a changed maximizing window.
- Search-probe inequalities checked independently for every tested update.
- Fixed-anchor repeat queries, strict ties, zeros, alphabets of sizes 1–4,
  empty matrices and `k` larger than the alignment included.
- Stable family through `k=128`: 129 old words, 8,128 retained frontier
  records, zero risky blocks, 129 ratio factors and one rejected search-root
  probe. Cold prefix construction uses 16,513 probes. Preparation/storage
  costs are separate and explicit.
- Exponential family through `k=16`: changing one binary column by `10^-12`
  creates 32,768 entrants from an empty old list.
- Example CLI with exact per-window outputs.
- Static synchronization of independent Challenge definitions/signatures and
  complete Solution proof source; no admissions, custom axioms or unsafe
  proof shortcuts in canonical or Solution source.
- Relevant pinned Mathlib APIs reviewed at commit
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
- Metadata validated against the official Palomar v0.4 schema.
- Independent agent source review found no mathematical blocker in the
  frontier partition, support-state searches, finite probe bounds, rescoring,
  maximum aggregation or perturbation construction. This is source review,
  not Lean kernel verification or independent human review.
- The final implementation rerun includes iterative packed-word power
  construction and linear window iteration; the counts above are from that
  rerun.

## Mathematical and formal scope

The 48 formal targets define actual finite words and raw products, a
three-state suffix-max dynamic program, the pruned enumerator and its
rejected frontier. They prove the complement partition, disjointness,
ratio-screened common-support entrants, new-support entrants, composed update,
changed-column rescoring, maximum aggregation and exponential perturbation
example. Finite prefix-probe and frontier-cardinality bounds are targets.

The Python implementation is independently checked rather than formally
refined from Lean. Its sorted frontier, binary search, packed codes, occurrence
index and dictionary implementation are outside formal scope, as are machine
bit costs and the stable-family operation derivation.

## Not executed or established

Lean elaboration/compilation, kernel verification, runtime axiom dependency
inspection, Comparator and NanoDa. No biological benchmark, optimized IPK
integration, universal speedup, low-memory guarantee, dynamic re-anchoring
bound or independent human review is claimed. Source review can miss
elaboration errors. The research result is Claimed; formal status is Partial.
