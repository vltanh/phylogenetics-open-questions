# Verification status

Snapshot: 2026-11-29, after [remote CI run 2, IntervalRF job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46270087037/job/141368814282),
at commit `84e8d3847ab3860916a61c7c4a77b6634c478ef2`.

- `lake build` passed for all seven Lean library modules (`Defs`, `Geometry`,
  `Distance`, `Collision`, `Prefix`, `Algorithm`, `Retry`) and both Palomar
  wrappers (`Challenge`, `Solution`). This includes the explicit bridge from
  rejection by the actual checker to the finite retry-tail bound.
- The strict axiom audit passed for all **117 project declarations**. It imports every library module and Solution
  with `import all`, checks all their declarations including auxiliaries, and
  rejects any axiom outside `propext`, `Classical.choice` and `Quot.sound`.
- The source-policy check and definition/statement/metadata synchronization
  check pass. There are eleven intentional `sorry` stubs in Challenge and none
  in the proof library or Solution.
- The final Python implementation passed again in remote CI: 29,635 exact rectangle-count checks,
  414 accepted and 564 rejected collision-heavy seeds, and 140 random multiset
  comparisons against an independent explicit oracle (at most two trials in
  those random comparisons).
- The six-page PDF was compiled twice and every page was visually checked.
- Metadata passed schema validation by the coordinating agent.
- Palomar Comparator passed all three replay engines: **Lean, NanoDa and
  con-ron**. All eleven advertised Challenge/Solution statements passed.
- No registry submission has been made.

The proof build, axiom audit and Comparator replay are complete. The
sorting/Fenwick refinement, machine-cost analysis and graph-to-interval
construction remain outside the formalization independently of the CI outcome.
