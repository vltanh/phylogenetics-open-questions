# Exact claim-to-source coverage

**Source-reviewed and uncompiled.** The 21 independent Palomar targets restate the complete supplied proof scripts. No kernel, Comparator or NanoDa execution is claimed.

| Paper statement | Lean target(s) | Mathematical content |
| --- | --- | --- |
| Theorem 1.1 | `four_vertex_recovery`, `connectivity_identifiable`, `variance_zero_iff_uniform`, `nonuniform_beta_inverse` | Strict inversion of both rates from observable finite moments, across arbitrary finite class counts. |
| Lemma 2.1 | `four_vertex_contrast`, `degreeVariance_eq`, `variance_pos_of_nonuniform` | Actual finite-sum kernel decomposition, weighted variance identity and strict positivity on every nonuniform positive vector. |
| Lemma 2.2 | `centered_wedge_beta`, `centered_triangle_beta`, `centered_star_beta`, `centered_wedge_pos`, `delta_inverse` | All-equal latent-label constraints and denominator positivity; no assumed inverse. |
| Lemma 2.3 | `uniform_cycles`, `uniform_inverse` | Actual centered finite kernel is idempotent; third/fourth cycle traces and rational inverse for unknown uniform class count. |
| Theorem 2.4 | `nondegenerate_detected`, `degenerate_iff` | Exact observable characterization of the equal-rate collapse. |
| Theorem 3.1 | `Atomic.support_recovered`, `Atomic.mass_recovered`, `Atomic.proportions_recovered` | Polynomial coefficient bridge, squared-annihilator positivity, Lagrange mass recovery, and repeated proportion multiplicities against arbitrary competitor size. |
| Corollary 3.2 | `full_affiliation_identifiable`, `centered_star_inverse` | Composition of the concrete rate inverse, centered-star power sums and atomic recovery. The competing rate contrast is proved nonzero from the observations. |

## Explicit interpretation boundaries

- Definitions are finite conditional-label sums. Conditional independence of the Bernoulli edges explains their interpretation as observable graph motif moments. A separate probability-space construction is not formalized.
- `SameFourData` states equality of stars up to order 3, the three-edge path, and centered wedge/triangle/four-cycle functions. These functions are polynomials of degree at most 4 in the centering constant and are determined by six raw motifs. They contain no parameter-identifiability hypothesis. Raw-polynomial expansion is proved in the paper and checked independently against a full graph law; the formal inverse uses the direct conditional sums.
- The vertex bound `max(4,2r+1)` counts vertices of the displayed motifs. The Lean theorem uses exactly the corresponding observable moments. Standard restriction/marginalization of a larger observed graph is not separately encoded.
- Formal equality of group parameters is equality of every proportion multiplicity. This is the full finite-multiset conclusion; no prior equality or bound on the competitor's group count is assumed.
- The algebraic Lean rate results allow arbitrary real rate values. Their probabilistic use in the paper restricts rates to `[0,1]`, giving a special case of the same finite-sum identities.
- `recover.py` is an exact-rational reference decoder, not formally verified software. It outputs rate values, a support-annihilator polynomial, its zero squared residual, a Stieltjes numerator, group count, and exact algebraic residue formulas. The residue representation is the same Lagrange selector calculation written as a rational function; program refinement, numerical root isolation and statistical error control are not claimed.
- Uniform affiliation identification is credited published work. The classical finite atomic argument and graph-homomorphism uniqueness background are not claimed as newly discovered general theory.

## Reproducible source checks

`lean/scripts/sync_targets.py --check` compares generated Challenge/Solution headers with the exact library headers and checks canonical definitions copied into the independent Challenge. The Challenge imports only Mathlib. `lean/scripts/check_sources.py` scans the library and Solution for admissions, custom axioms and unsafe shortcuts. `lean/scripts/Audit.lean` is a future executable axiom audit over all project declarations, including helpers and Solution; it has not been run.
