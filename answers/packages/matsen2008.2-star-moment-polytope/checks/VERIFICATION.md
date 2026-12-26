# Verification record

## Status

- Built the package with the pinned Lean and Mathlib versions.
- Audited 229 project declarations. The proof dependencies were limited to
  `propext`, `Quot.sound`, and `Classical.choice`.
- Replayed all 16 Palomar Comparator targets from the Challenge and Solution
  exports. The Lean and NanoDa kernels both accepted the Solution.

The exact algebra and constructive certificate identities were independently
reviewed. The independent Challenge contains 16 intentional statement
placeholders.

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

These computations check the formulas independently. The Lean library and
manuscript prove the infinite family uniformly.

## Formal scope

`InStar` is the exact finite convex hull of endpoint Fourier profiles from Matsen–Mossel–Steel (2008). The original continuous-time star process is represented through that established endpoint model. Both directions between the full model's moment projection and finite cardinality mixtures are proved by `full_star_projection` and `projection_realizable`, assembled as `full_projection_iff_halfspaces`. The Lean library proves full-law normalization, full Fourier moments, the ordinary finite marginal identity, uniform-active-triple membership, and full nonmembership for the infinite family.

`normalized_four` and `normalized_five` are stated for the projection. The interpretation as exchangeable slices follows by symmetrizing active sets; no separate general permutation-averaging library is claimed. The O(n) arithmetic-operation count is the transparent loop count of the reference algorithm, not a formal RAM-cost proof or a bit-complexity theorem.

The polytope is closed: endpoint fidelities 0 and 1 are admitted. No positive-finite-component branch-length refinement is claimed.

## Integration review

The coordinating agent checked the mathematical scope and source correspondence,
validated metadata against the official v0.4 schema, and checked written
Challenge/Solution signature identity and definition independence. The manuscript
PDF was rendered and visually reviewed. The archive is generated with a static
source report and per-file SHA-256 manifest. Archive byte identity is checked.
