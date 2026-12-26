# Local verification

The pinned Lake build and axiom audit pass for the library and Solution. Local Comparator accepts the Solution against the independent Challenge with Lean, NanoDa and verified Con-Ron. The library and Solution use only propositional extensionality, classical choice and quotient soundness.

Run `lake build` in `lean/`. The independent Challenge and Solution use this configuration.

- `lean/palomar/CertifiedSelection/comparator.json`

Lean proves the finite path certificate, the frontier invariant and evaluation bound, normalization, greedy failure for smoothed ungapped profiles, the word overlap and ranking rules, comparison counts, root coverage, retained hits under restriction and a sharp consensus loss bound. The software, running times, HMMER reporting behavior and alignment metrics are empirical. The hit identity assumes unchanged reports on routed pairs and fixed ranking keys. The loss bound assumes fixed nonnegative masses and bounded support totals.
