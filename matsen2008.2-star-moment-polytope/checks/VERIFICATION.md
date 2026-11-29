# Verification record

## Status

**Reviewed Lean source draft; compiler and proof-kernel validation not run.** The user explicitly permits no compilation. No Lean, NanoDa, con-ron or Comparator acceptance is claimed. `sorry` is reserved for independent Challenge declarations. The proof library and Solution have no intended new axioms or proof placeholders.

The mathematical proof was checked by exact algebra, constructive certificate identities, and parent-agent review. Static statement matching is distinct from elaboration or kernel proof checking.

## Exact implementation checks

`python checks/verify.py` passed with integer/rational arithmetic:

| Check | Count |
|---|---:|
| Vertex inequalities and exact factorization | 69,977 |
| Rational mixture reconstruction, at most three cardinalities | 2,910 |
| Four-/five-taxon exact grid comparison | 4,050 |
| Five-taxon raw probability/Fourier coordinates | 32 |
| All proper marginal tests, n=6 through 200 | 19,305 |
| Direct full Fourier computations, n=6 through 9 | 960 |

These computations are independent checks of the formulas. They do not prove the infinite family by enumeration. Uniform arguments appear in the manuscript and Lean drafts.

## Formal scope

`InStar` is the exact finite convex hull of endpoint Fourier profiles from Matsen–Mossel–Steel (2008). The original continuous-time star process is represented through that established endpoint model. Both directions between the full model's moment projection and finite cardinality mixtures are now proved: `full_star_projection` and `projection_realizable`, assembled as `full_projection_iff_halfspaces`. The draft proves full-law normalization, full Fourier moments, the ordinary finite marginal identity, uniform-active-triple membership, and full nonmembership for the infinite family. It does not assume these conclusions as hypotheses.

`normalized_four` and `normalized_five` are stated for the projection. The interpretation as exchangeable slices follows by symmetrizing active sets; no separate general permutation-averaging library is claimed. The O(n) arithmetic-operation count is the transparent loop count of the reference algorithm, not a formal RAM-cost proof or a bit-complexity theorem.

The polytope is closed: endpoint fidelities 0 and 1 are admitted. No positive-finite-component branch-length refinement is claimed.

## Remaining gates

1. Compile all Lean source and independent Challenge/Solution modules at the pinned versions; correct elaboration/API issues if any.
2. Run the actual Comparator and available independent kernels, and preserve their reports.
3. Obtain independent human mathematical and priority review.
4. Extend the H-description beyond the sharp pair/fourth-moment projection; higher-order constraints remain open.

## Integration review

The coordinating agent checked the mathematical scope and source correspondence,
validated metadata against the official v0.4 schema, and checked written
Challenge/Solution signature identity and definition independence. The manuscript
PDF was rendered and visually reviewed. The archive is generated with a static
source report and per-file SHA-256 manifest; archive byte identity is checked.
These steps do not run Lean or establish elaboration or kernel acceptance.
