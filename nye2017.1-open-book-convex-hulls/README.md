# Partial: exact convex hulls in open books

Question **nye2017.1** asks for a geometric characterization of convex hulls in phylogenetic tree space. This package gives an exact answer for **every single open-book product** `R^d × Spider_k`, with arbitrary spine dimension, number of pages, and sample size. The unrestricted BHV problem remains open here.

## Result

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

Thus the sharp finite-sample bound is `min(d+1, m)` for `m ≥ 3`; three occupied pages suffice for equality. This handles arbitrarily many taxa through the compatible-common-split BHV product construction described in the paper. It does not cover several simultaneous branching factors.

Projection onto a fixed hull reduces to one Euclidean quadratic program per nonempty page. The included exact rational reference solver enumerates active supports and returns independently checkable feasibility and supporting-hyperplane certificates. Its worst-case running time is exponential; the finite hull representation also supports ordinary numerical QP solvers.

Unoccupied pages add only the common spine, so solving just the occupied pages suffices; if every observation is on the spine, solve that single polytope. A nonempty sample therefore needs at most `min(k, m)` quadratic programs. The reference solver can retain redundant pages to audit their certificates as well.

## Prior work and novelty boundary

The two-dimensional three-point picture already appears in Lin, Sturmfels, Tang and Yoshida (2017), Example 9. Lubiw, Maftuleac and Owen (2020) study convex hulls in general two-dimensional CAT(0) complexes. Takazawa and Sei (2024), Section 4.1, use a closely related crossing construction in `Spider_3 × R`. These are credited antecedents. The proposed contribution is the uniform arbitrary-dimensional, arbitrary-page exact formula, the three-page affine saturation theorem for arbitrary positive radii, and the proof/certificate package. The source audit found no statement of that full combination; this is a bounded literature search, not a guarantee of novelty.

## Contents

| Path | Purpose |
| --- | --- |
| [docs/paper.pdf](docs/paper.pdf), [source](docs/paper.tex) | Research manuscript, proofs, source attribution, limitations |
| [docs/SOURCE_AUDIT.md](docs/SOURCE_AUDIT.md) | Repository and primary-literature checks |
| [docs/PROOF_MAP.md](docs/PROOF_MAP.md) | Exact paper/Lean correspondence and formal boundary |
| [docs/SELECTION.md](docs/SELECTION.md) | Shared PCA question triage and repository audit |
| `lean/OpenBookHull/` | Complete coordinate proofs, without proof holes |
| `lean/palomar/OpenBookHull/` | Independent Challenge, standalone Solution, metadata and Comparator configuration |
| [SUBMISSION.md](SUBMISSION.md) | Palomar handoff and commands |
| [checks/solver.py](checks/solver.py) | Exact rational hull/projection reference implementation |
| [checks/verify.py](checks/verify.py) | Independent algebra, rank and certificate checks |

## Validation status

**Partial research result; Lean proof draft source-reviewed but uncompiled.** There are no `sorry`, `admit`, or custom axiom declarations in the proof library or standalone Solution. The Challenge intentionally contains 17 statement holes. The definitions and target signatures are generated literally from the library and checked for drift. The model-to-metric identification and BHV graph embedding are explained mathematical interfaces, not Lean graph/topology formalizations.

Exact rational checks pass: 280 complete mixture-crossing expansions, 100 three-crossing recovery identities, 180 affine-rank configurations, 33 projection instances, 100 valid page certificates, and rejection of 200 corrupted certificates. Metadata is checked against the bundled official Palomar v0.4 schema. The manuscript PDF is rendered and visually reviewed.

Lean elaboration, compilation, kernel checking, axiom-audit execution, Comparator/NanoDa execution, human review, and external Palomar submission have **not** been performed. “Source-reviewed” is not a claim of kernel verification.

Run the completed non-Lean checks from this directory:

```sh
python3 checks/verify.py
python3 checks/check_sources.py
python3 lean/scripts/sync_palomar.py --check
```

Future Lean validation uses `leanprover/lean4:v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, inherited from the requested reference layout. See `SUBMISSION.md`.

The-Anh Vu-Le directed the research; OpenAI Codex (GPT-6 Astra Pro) prepared the mathematical arguments and files. No source-author endorsement or human proof review is implied. Apache-2.0.
