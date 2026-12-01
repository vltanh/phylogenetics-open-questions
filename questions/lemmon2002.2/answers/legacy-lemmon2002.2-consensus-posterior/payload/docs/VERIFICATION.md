# Verification record

This is a source-reviewed mathematical and Lean draft, not a kernel-checked formalization. The exact checks below were independently rerun by the parent research agent.

| Check | Status and scope |
| --- | --- |
| Actual JC likelihood | Exact rational evaluation of the 16-state pruning sum; both polynomial identities and strict ordering checked at 190 interior rational fidelities each |
| Site-probability normalization | All 256 patterns summed to one for two edge vectors |
| Prior integration | Exact multi-affine cubature on 15 five-dimensional boxes agrees with pruning at the means; exact posterior `(31,11,11)/53` |
| Source-to-kernel reduction | 726 enumerated states, populations 1–5, strict and probability CP; literal elite retention, one mutable copy, pruning coin, NNI proposal, and improve selection equal the reduced kernel |
| Finite-chain calculations | Every tested row stochastic; wrong-consensus invariance, drift, positive progress, and 696 exact absorption solutions checked |
| Terminal and error formulas | Ten population/policy laws, 78 finite-horizon bounds, 49 exact TV formulas and 49 strict monotonicity comparisons |
| Total | **5,608 exact rational assertions passed**, recorded in `checks/verification.json` |
| Challenge and Solution | 27 exact target signatures; copied definitions identical to `Defs.lean`; 27 intentional Challenge holes |
| Admission scan | No `sorry`, `admit`, custom `axiom`, or `native_decide` in library or Solution |
| Paper correspondence | Every numbered result maps to the draft declarations in the paper, README, and metadata; original-source parameter and stopping boundaries disclosed |
| Metadata | Public formalization.yaml v0.4 schema; one declaration per alignment field; source-reviewed/uncompiled status explicit |
| Archive | All source bytes and per-file SHA-256 manifest checked; standalone LICENSE and pinned dependencies included |
| PDF | Six-page typeset paper rendered and visually reviewed; no clipped text or overfull boxes observed |

The exact simulator is a check of the specified mathematical algorithm, not a run of MetaPIGA. The finite enumerations support the arbitrary-population proofs; they do not establish them by themselves.

## Source-level formal review

The development uses the actual pruning polynomial, actual nested interval integrals, and actual iterates of finite Markov kernels. Parent-agent review checked the assumptions, source reduction, stochastic-kernel proof structure, geometric drift, mass partition, and integral bridge. The finite-posterior and sharp-boundary statements were checked against their Lean hypotheses. API names were checked against the pinned Mathlib source, including `intervalIntegral.integral_finsetSum`, `continuous_finsetSum`, geometric-power convergence, and finite product/sum identities. Source review cannot rule out elaboration or tactic failures.

The potential is zero in every homogeneous state, so the drift argument includes both frozen wrong consensus states. A mixed state cannot create a new nonzero label, giving the exact invariant wrong-consensus mass; its potential controls its probability. The proof does not silently assume eventual absorption. The prior integration is implemented both on `[0,1]^5` and on normalized `[l,u]^5`, rather than only checking a product-of-means definition.

## Not run or certified

- Lean compilation or kernel checking.
- Runtime transitive axiom audit (`lean/scripts/Audit.lean` is supplied for a future run).
- Comparator or NanoDa.
- MetaPIGA executable/UI verification.
- Human line-by-line proof review, exhaustive novelty certification, Palomar submission, or acceptance.

`lakefile.toml` uses `autoImplicit = false`; theorem binders are explicit. The intended permitted axioms are Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. Their actual transitive use has not been measured because the runtime audit was not executed.
