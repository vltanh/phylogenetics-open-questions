# Status

- **Catalogue question `moutet2025.1`: Claimed.** The requested O(nb) marginal
  graph construction is obtained as O(n(b+1)), including b = 0, from sorted
  gap-form input. The claim is relative to the cited published DPP model and
  correctness results.
- **Formalization: Partial.** New endpoint, local-rule, optimum-transfer, and
  physical deletion-cost arguments are covered by 16 targets that passed the pinned build, axiom audit and default Lean Comparator.
  Published theorems and datatype/algorithm interfaces remain explicit.
- **Paper and package:** prepared for review; no external submission or acceptance.
- **Novelty:** completes an optimization explicitly anticipated by the original
  authors. It does not claim the earlier endpoint lemmas or ordinary DAG queries
  as new discoveries. Literature search is documented but not exhaustive peer review.

Remaining work includes concrete datatype and implementation refinement, NanoDa,
and empirical benchmarking on long alignments. The separate affine-cost and mixed-indel questions remain outside
this result. No repeated work on existing repository attempts is included.
