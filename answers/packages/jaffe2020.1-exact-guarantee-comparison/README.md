# Exact comparison of the NJ and SNJ recovery certificates

Question: **`jaffe2020.1`**, Jaffe et al. (2021), Section 6, p. 133. Imported from PR #191; catalogue status: **Claimed**. The accompanying answer is unpublished.

## Result

For an arbitrary finite unrooted binary tree with at least four leaves, let `R` be its multiplicative leaf-affinity matrix, `B = R − I`, and `η` the largest edge affinity. Write `q = √η`, `r* = min_{i ≠ j} Rᵢⱼ`, and define

\[
a=(1-q)r_*,\qquad z=(q^{-1}-1)\lVert B\rVert_2.
\]

In real symmetric matrices with zero diagonal, the closed Atteson certificate is the asymmetric box

\[
\mathcal A=\{E:-(1-q)B_{ij}\le E_{ij}\le(q^{-1}-1)B_{ij}\},
\]

and the spectral certificate of radius `b` is `S_b = {E : ‖E‖₂ ≤ b}`. The exact comparison is

\[
S_b\subseteq\mathcal A\iff b\le a,
\qquad
\mathcal A\subseteq S_b\iff z\le b.
\]

For the **original** SNJ radius `τ` in Theorem 4.9, **`τ < z` always holds**, in both parameter regimes and for heterogeneous edges. Thus `S_τ` is strictly contained in the Atteson box when `τ ≤ a`; otherwise the two certificate sets are incomparable. The SNJ spectral ball never contains the whole Atteson box.

The forward test is unchanged when all estimated off-diagonal affinities must lie in `(0,1)`. Reverse noncontainment has a witness strictly inside the Atteson box and realized by changing only pendant lengths of the same tree. The norm is Mathlib's actual Euclidean operator norm, not an assumed scalar function. Tree norm bounds are proved from an explicit recursive binary tree.

The published bounds `δ, ξ` apply to directional determinants. They remain separate from the actual maximum symmetric affinity `η`; the proof uses `0 < δ ≤ rₑ ≤ η ≤ ξ < 1` and retains any source-admissible `δ, ξ`.

These are comparisons of **sufficient certificates**. No comparison of empirical accuracy, success probability, or actual algorithmic failure is claimed. The paper cites the original NJ/SNJ recovery results as background; they are not formalized again here. Stronger NJ guarantees and optimal algorithm-specific neighborhoods are outside this result.

## Files

| Path | Contents |
|---|---|
| `docs/paper.tex`, `docs/paper.pdf` | Six-page self-contained draft, proofs, citations, and exact paper/Lean map |
| `lean/GuaranteeComparison/` | Canonical definitions and five proof modules |
| `lean/palomar/GuaranteeComparison/Challenge.lean` | Independent copied definitions and 18 intentional target holes |
| `lean/palomar/GuaranteeComparison/Solution.lean` | Identical target signatures with complete proofs from the library |
| `lean/palomar/GuaranteeComparison/comparator.json` | Comparator configuration, including NanoDa request |
| `lean/palomar/GuaranteeComparison/formalization.yaml` | Schema v0.4 metadata and accurate verification disclosure |
| `lean/scripts/Audit.lean`, `lean/scripts/FullAudit.lean` | Reproduce target and full development axiom audits |
| `lean/scripts/sync_palomar.py` | Reproduces copied definitions, target signatures, wrappers and audit |
| `checks/verify.py`, `checks/results.json` | Independent graph/path-product and numerical spectral checks |
| `checks/static_check.py`, `checks/static-results.json` | Source hygiene, exact signature/definition synchronization and schema validation |
| `RESEARCH.md`, `checks/VERIFICATION.md` | Prior-work audit, primary sources, scope, verification record |
| `submission.zip`, `submission.sha256`, `MANIFEST.sha256` | Palomar preparation archive and integrity records |

Challenge and Solution intentionally use the same definition names in separate environments. **Do not import them together.** Challenge imports only Mathlib and includes its own definitions; Solution imports the substantive proof library. Comparator performs the intended separate-environment comparison after compilation.

## Verification status

**Verified in the pinned Lean environment on November 30, 2026.** The full project builds, all 18 original target signatures pass Comparator with the Lean and NanoDa kernels, and a transitive audit of all 235 development declarations finds only `propext`, `Classical.choice`, and `Quot.sound`. Proof-development files and Solution contain no `sorry`, `admit`, added `axiom`, `unsafe`, or `native_decide`. Only Challenge's 18 deliberate holes remain. Original definitions and theorem signatures are preserved.

Mathematical proofs were independently reviewed by the coordinating agent. The updated PDF was rebuilt and all six pages visually inspected. A separate graph-based checker covers 84 trees with 4–32 leaves, 9,732 rational path entries and pendant identities, 84 exact cherry bounds, 522 exact row bounds, and 13,056 small-tree box vertices. It also checks 77 positive one-pair witnesses and 84 strict upper witnesses. Floating-point spectral calculations are explicitly separated from exact rational checks.

Pinned environment: Lean `v4.37.0-rc1`; Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. See `lean/lake-manifest.json` for all dependencies.

## Reproduction

From this directory:

```bash
python checks/verify.py
python checks/static_check.py
python lean/scripts/sync_palomar.py --check
latexmk -pdf -halt-on-error -interaction=nonstopmode -cd docs/paper.tex
python checks/package.py
```

Python checks need `numpy`, `PyYAML`, and `jsonschema`; other imports are standard library. The source/schema check runs no Lean. To reproduce formal verification in the pinned environment:

```bash
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/FullAudit.lean
lake env lake comparator --config=palomar/GuaranteeComparison/comparator.json
```

The manifest is pinned; do not replace it with newer dependency revisions when reproducing this draft. Comparator must be available in the environment for the last command. The archive is prepared for submission, but has not been uploaded to Palomar and has no registry acceptance claim.

The work is AI-assisted and has not had independent human review. See the manuscript, metadata, and verification record for precise scope.
