# Verification scope

## Performed

- Mathematical source review of the raw proper source, equal-length phase
  characterization, uniform conditional weights, disjoint lattice cells,
  extremal index sum and attaining masks.
- Exact independent forward-DP checks: 15 unmasked lengths; **1,099 exhaustive
  masks** through length 4; **1,022 history subsets** through length 8;
  **6,120 geometric-perturbation subset checks**; 120 literal sampled alignments;
  12 larger optimal-mask certificates.
- Rational arithmetic throughout. The graph DP uses primitive transitions and
  silent exits; it is compared with the closed-form path formula rather than
  recomputing only the same closed form.
- 25 independent Challenge/Solution targets: copied definitions and signatures
  plus proof replay are checked byte-for-byte by `lean/scripts/sync_package.py`.
- Static admission scan of proof library and Solution. Only the intentionally
  unproved Challenge specifications contain proof holes.
- Metadata checked against the official formalization.yaml v0.4 schema.
- Manuscript rendered and visually inspected before delivery.
- Deterministic archive with a SHA-256 manifest checked against source bytes.

## Not run or claimed

No Lean compilation, elaboration, kernel checking, executed axiom audit,
Comparator or NanoDa run. No Palomar submission/acceptance. No human peer review,
exhaustive novelty certification, biological model validation, or verified
Python extraction/refinement. The draft uses standard Mathlib proofs and
explicit finite definitions; its actual elaboration remains an external review
gate. The source properness argument uses standard geometric waiting-time facts.

The paper's exact integer budget is formalized as the lower bound, attaining
masks, and q²≤2|W|+q; the displayed ceiling formula and asymptotic wording are
arithmetic interpretations. The total-variation formula is formalized by the
two count classes in its half-L1 expression. These representation choices are
stated in the manuscript.
