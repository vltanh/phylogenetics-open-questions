# Lean verification and scope

The project pins Lean v4.37.0-rc1 and Mathlib revision `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The pinned build and the standard-axiom audit passed. The audit checks all 123 declarations of the definitions and Solution, including private declarations. Comparator matched all nine Challenge and Solution signatures. Lean, NanoDa and con-ron each accepted the Solution. The Challenge retains its nine deliberate proof placeholders.

- The three five-leaf shapes have concrete label permutations, pairing labels and hybrid-dependent restrictions. For the completion lemma, a relabelling theorem reduces the first profile to each of three identity orders. Lean then checks the finite comparison against every permuted shape. This replaces the manuscript’s analytic case analysis with a kernel-checked finite proof of the same result in that model.
- Vote support disjointness, clean vote counts, false vote counts and unique plurality formalize the deterministic budget argument.
- The distance lower bound uses an injective set of extra disagreement witnesses. The midpoint lemma constructs a common erasure and substitution observation at the distance cutoff. The tree NNI construction and its graph interpretation remain manuscript-level.
- The two port lemmas formalize the fifth-leaf witness and the intersection identifying the hybrid port. Global graph restriction and its bridge to the finite census, rooted-cluster assembly and runtime remain manuscript-level.

Run the checks from `lean/`.

```sh
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QuartetCorrection/comparator.json
```

The standalone archive includes the manuscript, decoder and verified Lean sources.
