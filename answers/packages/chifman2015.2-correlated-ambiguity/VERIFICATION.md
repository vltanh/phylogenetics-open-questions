# Current verification (2026-12-01)

Catalogue status remains **Partial**. Pinned build, all 17 original targets, enforcing whole audit (195 public/private declarations), con-ron (28,648 verified exported declarations), NanoDa and Lean passed. See [docs/AUDIT.md](docs/AUDIT.md) and `checks/integration-evidence`. The original manuscript/PDF remain unchanged.

The source-creation record below is retained as historical provenance; its uncompiled/not-run wording predates this repair. No external submission or human review is claimed.

---

# Verification record

## Mathematical scope

The new formal statements concern finite real arrays, actual matrix rank, and Frobenius distance to the set of matrices of bounded rank. The model is explicitly implemented: report `{true state, seed}`, distribute its mass equally, and pool independent seed pairs shared across the wrong split. The proof derives the limiting law, its matrix inverse and inverse norm, the rank-distance lower bound, stochastic contraction, and the finite-JC terminal bound.

The main theorem quantifies over all finite nonempty alphabets, all latent laws, and all admissible rank thresholds. The paper states `k ≥ 2`; the formal threshold assumptions already exclude `k = 1`. The species-tree interpretation uses the standard conditional independence of substitution processes along four added pendant segments. The MSC genealogy process, a matrix-exponential CTMC construction, and empirical laws of large numbers are background interpretation, not newly formalized stochastic models or numbered formal claims.

The rank-gap proof uses a rational sufficient gap `1/[k²(16k−15)]`. It does not claim the optimal SVD-tail constant. The actual Frobenius rank score is used throughout; no abstract score axiom replaces it.

## Checks performed

- Mathematical derivation of the ambiguity channel, paired seed law, flattenings, rational inverse certificate, and uniform pendant extension.
- Source inspection against the pinned Mathlib `v4.37.0-rc1` APIs for matrix rank, Kronecker multiplication, Frobenius norms, distance to a set, and Neumann-series invertibility.
- Independent agent review of the full paper and all proof modules, including the pinned Mathlib norm, rank, distance, and product APIs, found no material mathematical or statement-alignment issue. This was a source review, not Lean elaboration or kernel verification.
- The six-page paper PDF was rendered and visually reviewed by the coordinating agent; no clipping or overflow was found. A subsequent citation repair added a direct primary source for the PAUP* usage claim; the PDF was rebuilt before final archive generation.
- Exact independent rational checks for alphabets of size 2 through 6: 2,274 pooled entries; 15 rank computations; 15 pair-inverse/norm identities; 40 leaf-inverse identities; 90 pointwise recovery identities; 15 terminal/contraction instances; 5 end-to-end CLI instances.
- Fifteen floating-point SVD comparisons, explicitly separate from the exact checks and unused in the proof.
- Generated Challenge/Solution definitions and all 17 target signatures match the library sources exactly.
- Static scan of library and Solution files for proof holes, additional axioms, unsafe definitions, and `native_decide`.
- Metadata schema validation and archive consistency checks are reproduced by the accompanying scripts.

The exact results are recorded in `checks/results.json`. Numerical checks corroborate examples and are not universal certificates.

## Not run

**Lean elaboration/compilation, Lean kernel verification, runtime axiom inspection, Palomar Comparator, and NanoDa were not run.** The requested deliverable is a manually reviewed proof-script draft. Static source checks cannot certify that every tactic elaborates. Expected proof dependencies are the standard `propext`, `Classical.choice`, and `Quot.sound`; the provided future audit is needed to confirm this.

Only `lean/palomar/Ambiguity/Challenge.lean` contains intentional target placeholders. The Solution imports the proof library; its copied definitions do not import the Challenge and its target statements are independently restated.

No external Palomar submission, registry acceptance, original-author endorsement, exhaustive priority certification, or independent human peer review is claimed.
