# Verification status

Snapshot: 2026-11-29, after [remote CI run 3, FilteredFibres job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46270087037/job/141368814463), at
commit [`84e8d3847ab3860916a61c7c4a77b6634c478ef2`](https://github.com/vltanh/phylogenetics-open-questions/commit/84e8d3847ab3860916a61c7c4a77b6634c478ef2).

- The normal Lean build passed for all seven library modules (`Defs`,
  `Pruning`, `Coordinates`, `Algebra`, `Observations`, `Main`, `Example`) and
  the standalone Palomar Challenge and Solution. This includes the bridge
  from the actual hidden-state Markov sum to the probability table, both
  inverse coordinate maps, the complete ambient fibre, and the open-interval
  nonidentifiability theorem.
- The strict axiom audit passed for all **216 library declarations**. It imports every library module and Solution
  with `import all`, inspects every project declaration including auxiliaries,
  and rejects axioms outside `propext`, `Classical.choice` and `Quot.sound`.
- Definition, statement and submission-file synchronization passed. The six
  intentional `sorry` stubs occur only in Challenge; none occurs in the
  mathematical library or Solution.
- The source-policy scanner passed locally after the final proof edits.
- The exact-arithmetic Python check passed in remote CI: 243 interior
  parameter vectors, all ten minority-pair classes and their complements,
  inverse coordinates, rational fibre perturbations, and equality of all
  twenty labelled conditional probabilities in the rational witness.
- The five-page PDF compiled without LaTeX warnings. Every rendered page was
  visually inspected; the manuscript includes the precise positive-fidelity
  and known-topology scope and a map from each new numbered result to Lean.
- Palomar Comparator accepted all six advertised Challenge/Solution
  statements. All three independent replay engines passed: **Lean, NanoDa
  and con-ron**.
- No registry submission has been made.

The proof build, axiom audit and Comparator replay are complete. The temporary
concatenation in `checks/diagnose_lean.py` helped collect errors
during development. Its output is not accepted as verification. The normal
library build above is the verification result.

The original question remains only partially answered: the paper settles the
simultaneous equal-cherry locus throughout the strict positive-fidelity
interior. Exactly one equal cherry, negative fidelities, topology changes,
larger models and an imposed clock remain outside its formalized scope. The
separate `research/UNVERIFIED-single-cherry.md` is an exploratory note, not a
theorem or part of the Palomar challenge.
