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
- All Lake targets built on Lean `v4.37.0-rc1` and Mathlib
  `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All 48 canonical and Solution
  statements match the original PR signatures.
- Both the canonical and independent Solution axiom audits found only
  `propext`, `Quot.sound` and `Classical.choice`.
- Sandboxed Comparator accepted all 48 statements from separately exported
  Challenge and Solution modules using the default Lean kernel. The temporary
  local configuration set `enable_nanoda: false`.
- The metadata passed the bundled Palomar v0.4 schema. The updated paper PDF
  was built with Tectonic, and the regenerated archive and file digests passed
  integrity checks.
- The original static review is recorded in `checks/source_review.json`.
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

The Python tests check the sorted frontier, binary search, packed codes,
occurrence index and dictionary implementation. The Lean statements cover
the underlying mathematical search and its finite bounds. The implementation,
machine bit costs and the stable-family operation derivation are outside formal
scope.

## Remaining checks

NanoDa, biological benchmarks, optimized IPK integration and independent
human review remain open. The measured probe comparison uses a prepared
anchor and a cold prefix baseline. The storage and re-anchoring costs
depend on the workload.
