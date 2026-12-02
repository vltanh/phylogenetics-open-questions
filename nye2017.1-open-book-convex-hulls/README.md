# Partial: finite hulls in two-dimensional orthant spaces and open books

Question **nye2017.1** asks for a geometric characterization of convex hulls in phylogenetic tree space. This strengthened package proves exact finite hulls for **every finite two-dimensional CAT(0) orthant space**, as well as every open book `R^d × Spider_k`. It settles the right-angle orthant case of the finite-stabilization conjecture of Lubiw, Maftuleac and Owen. General higher-dimensional BHV hulls remain open here.

## All two-dimensional orthant spaces

Let the link be any finite simple triangle-free graph with `N` vertices (rays). After an exact origin-membership test and original-pair ray-crossing initialization, **2N synchronous boundary-update rounds suffice**. The resulting quadrant polygons form the actual geodesic hull, so every finite hull in this class is compact and closed. The algorithm is polynomial in rational input size and uses exact rational arithmetic; its boundary relaxation costs `O(m N²)` operations for `m` observations.

This includes arbitrary products `Spider_k × Spider_l` and the whole **reduced unrooted five-leaf BHV space**, whose compatibility link is the Petersen graph. Pendant coordinates are omitted or fixed across the sample. An additional varying Euclidean factor is outside this theorem.

The proof uses reciprocal radii. Every boundary update becomes `x ↦ a x + b`, with `a,b > 0`. A nonincreasing two-step update is already dominated by an original-pair crossing seed. Bellman infima are proved to be finite candidate minima; a rank induction then constructs exact minimizing walks of fewer than `2N` edges. When the origin is absent, at most two rays are occupied, and both extrema reduce to seed-or-one-step values. No hull closedness or optimizer is assumed.

The reference solver handles arbitrary triangle-free links, axis observations, repeated inputs, empty samples, and isolated rays. It returns quadrant polygons and finite walk witnesses. Independent reciprocal-potential inequalities plus those witnesses certify every outer endpoint. Explicit examples demonstrate failure of a one-pass formula and four successive necessary update rounds.

## Arbitrary-dimensional open books

For observations `(page, x, r)` with `r ≥ 0`, form the finite set `G` of original spine observations and the crossings

\[
z(p,q)=\frac{s x+r y}{r+s}
\]

of original observations on distinct pages with positive radii. Put `C = conv(G)`. The hull in page `j` is exactly

\[
H_j=\operatorname{conv}\bigl(A_j\cup(G\times\{0\})\bigr).
\]

No iterative crossing generation and no topological closure are required. Every finite-sample page is a compact polytope. When at least three pages contain positive-radius observations, the spine hull has the full affine span of all input projections, and every occupied page satisfies

\[
\dim H_j=\dim\operatorname{aff}\{x_i\}+1.
\]

Thus the sharp finite-sample bound is `min(d+1, m)` for `m ≥ 3`; three occupied pages suffice for equality. This handles arbitrarily many taxa through the compatible-common-split BHV product construction described in the paper.

Projection onto a fixed hull reduces to one Euclidean quadratic program per nonempty page. The included exact rational reference solver enumerates active supports and returns independently checkable feasibility and supporting-hyperplane certificates. Its worst-case running time is exponential; the finite hull representation also supports ordinary numerical QP solvers.

Unoccupied pages add only the common spine, so solving just the occupied pages suffices; if every observation is on the spine, solve that single polytope. A nonempty sample therefore needs at most `min(k, m)` quadratic programs. The reference solver can retain redundant pages to audit their certificates as well.

## Prior work and novelty boundary

Lin, Sturmfels, Tang and Yoshida (2017) already give the two-dimensional open-book example and arbitrarily high-dimensional three-point BHV hulls. Lubiw, Maftuleac and Owen (2020) prove the skeleton reduction and provide a polynomial LP algorithm for the **closure** of a two-dimensional hull, including the reciprocal linearization used here. Their Conjecture 1 leaves finite stabilization open. Takazawa and Sei (2024), Section 4.2, still explicitly report two-dimensional closedness as open. The new contribution is original-pair seed absorption and finite attainment for all right-angle orthant links, plus the retained arbitrary-dimensional open-book results.

Targeted repository and 2019–2026 literature searches found no prior resolution of this class. The audit records the bounded search and an unfinished Lin-project appendix whose broader claim has an unwritten proof. The package remains **Partial** for the catalogue question; no unrestricted BHV solution is asserted.

## Contents

| Path | Purpose |
| --- | --- |
| [docs/paper.pdf](docs/paper.pdf), [source](docs/paper.tex) | Research manuscript, proofs, source attribution, limitations |
| [docs/SOURCE_AUDIT.md](docs/SOURCE_AUDIT.md) | Repository and primary-literature checks |
| [docs/PROOF_MAP.md](docs/PROOF_MAP.md) | Exact paper/Lean correspondence and formal boundary |
| [docs/SELECTION.md](docs/SELECTION.md) | Shared PCA question triage and repository audit |
| `lean/OpenBookHull/` | Coordinate hull and finite affine-network proofs, without proof holes |
| `lean/palomar/OpenBookHull/` | Independent Challenge, standalone Solution, metadata and Comparator configuration |
| [SUBMISSION.md](SUBMISSION.md) | Palomar handoff and commands |
| [checks/orthant_solver.py](checks/orthant_solver.py) | Polynomial rational solver for arbitrary two-dimensional orthant links |
| [checks/verify_orthants.py](checks/verify_orthants.py) | Exact stabilization, absorption, and independent walk-certificate checks |
| [checks/solver.py](checks/solver.py) | Exact open-book hull/projection reference implementation |
| [checks/verify.py](checks/verify.py) | Independent algebra, rank and certificate checks |

## Validation status

**Partial research result; Lean proof draft source-reviewed but uncompiled.** There are no `sorry`, `admit`, or custom axiom declarations in the proof library or standalone Solution. The Challenge intentionally contains 29 statement holes. The definitions and target signatures are generated literally from the library and checked for drift. The full abstract affine-network outer/inner stabilization and certificate arguments are formalized. The cited skeleton geometry, triangle-free realization of the explicit local seed conditions, origin preprocessing, and BHV graph/metric identification are paper interfaces. See the precise proof map.

New exact checks pass on 704 samples over 44 triangle-free links: 2,085 seed-absorption conditions, 20 fixed-seed returns, 704 independent outer certificates, and rejection of 525 corrupted certificates. The explicit four-update example reaches radius `299285/143739`.

Open-book rational checks pass: 280 complete mixture-crossing expansions, 100 three-crossing recovery identities, 180 affine-rank configurations, 33 projection instances, 100 valid page certificates, and rejection of 200 corrupted certificates. Metadata is checked against the bundled official Palomar v0.4 schema. The manuscript PDF is rendered and visually reviewed.

Lean elaboration, compilation, kernel checking, axiom-audit execution, Comparator/NanoDa execution, human review, and external Palomar submission have **not** been performed. “Source-reviewed” is not a claim of kernel verification.

Run the completed non-Lean checks from this directory:

```sh
python3 checks/verify_orthants.py
python3 checks/verify.py
python3 checks/check_sources.py
python3 lean/scripts/sync_palomar.py --check
```

Future Lean validation uses `leanprover/lean4:v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, inherited from the requested reference layout. See `SUBMISSION.md`.

The-Anh Vu-Le directed the research; OpenAI Codex (GPT-6 Astra Pro) prepared the mathematical arguments and files. No source-author endorsement or human proof review is implied. Apache-2.0.
