# Five necessary cherry equations

**Partial progress on catalogue question `ferretti1995.3`**, Ferretti and Sankoff (1995), Section 5.3, pp. 155–156.

The source asks for two further dependencies among the four displayed quadratics, with coefficients that are quotients of polynomials in the frequencies (p. 156). It imposes no regularity requirement. **This package does not produce those two dependencies and does not settle that literal request.** It establishes a correction to regular local equation elimination, which is an additional, explicitly stated scope restriction.

The development shows that **none of the four can be removed by a regular local elimination**, and that an earlier reduction already lost a necessary fifth quadratic. Arbitrary rational identities with poles on the model are a different matter and are not denied.

## Results

Write the quartet spectrum as a 4 × 4 matrix `F`, with rows indexed by the first cherry and columns by the second. Project each row or column `x` to `(x₂−x₃, x₁−(c−1)x₃−cx₄)` and take all two-by-two determinants. These give twelve explicitly defined cherry minors, valid on the original asymmetric model.

- On `c(f₂−f₃)(f₅−f₉) ≠ 0`, exactly five selected residual equations characterize this twelve-minor family. Three global polynomial identity schemes certify the reduction.
- Five pivot entries have an explicit affine inverse in terms of the five residuals, preserving the other eleven entries. This gives an exact quartet completion procedure.
- Every polynomial syzygy coefficient vanishes at every chart common zero. The same statement holds modulo the normalization equation. Consequently regular rational coefficients cannot eliminate any one of the five, including any of the original four.
- An explicit normalized algebraic section proves that the residuals have no polynomial relation over any infinite field with `c(c+1) ≠ 0`.
- For every `c>0`, a strictly positive source-model spectrum lies in the chart. Increasing its last entry by any `t>0` and renormalizing preserves the source's four equations while violating the fifth; each coordinate changes by less than `t`.

The chart theorem concerns the **twelve defined cherry minors**. It does not assert completeness for every quadratic invariant, the full phylogenetic ideal, the excluded anchor loci, or the full stochastic image. No result is conditional on the authors' predicted dependencies or an assumed rank statement.

## Deliverables

| Path | Content |
|---|---|
| `docs/paper.pdf`, `docs/paper.tex` | Seven-page, self-contained mathematical draft |
| `lean/CherryCorrection/` | Definitions and checked proofs |
| `lean/palomar/CherryCorrection/` | Independent Challenge, matching Solution, Comparator configuration, v0.4 metadata |
| `lean/scripts/Audit.lean`, `lean/scripts/FullAudit.lean` | Reproduce original target and full development axiom audits |
| `docs/claim-map.tsv` | Paper, library declaration and Palomar target correspondence |
| `docs/research-notes.md` | Source provenance, prior-work screening, route changes and limitations |
| `checks/verify.py`, `checks/results.json` | Exact symbolic and rational cross-checks |
| `checks/package_check.py` | Source/package synchronization, placeholder and metadata checks |
| `submission/package.zip` | Self-contained submission bundle with a hash manifest |

## Verification status

**The advertised cherry-minor theorems are verified; the catalogue result remains Partial.** The pinned project builds, all 28 original target signatures pass independent Lean and NanoDa Comparator checks, and a transitive audit of all 181 development declarations finds only `propext`, `Classical.choice`, and `Quot.sound`. There are no proof-development admissions or project axioms. Challenge has 28 intentional placeholders. All 45 original library theorem statements and all target signatures are preserved. The reserved helper identifier `variables` is escaped, and five definitions are marked noncomputable; their mathematical bodies are unchanged.

These formal checks certify the regular-elimination obstruction and the stated five-equation cherry-minor chart. They do not settle the source's unrestricted rational-dependency request. The original PR remains open. See `checks/VERIFICATION.md` for evidence and source scope. No Palomar submission or acceptance is claimed.

The independent checks confirm the four source transcriptions, 33 polynomial syzygy instances, the five Euler identities, the Jacobian, the normalized section, all sixteen hidden-state witness probabilities, 120 rational completion roundtrips and 90 positive normalized perturbations. PDF pages were rendered and visually inspected.

Run the non-Lean checks from this directory:

```sh
python3 checks/verify.py
python3 lean/scripts/sync_challenge_defs.py --check
python3 checks/package_check.py
```

`checks/verify.py` requires SymPy; the package check requires PyYAML and jsonschema. No script above invokes Lean or Lake. The pinned Lean toolchain and complete Lake dependency manifest match the reference layout. To reproduce formal verification, run `lake build` from `lean/`, then `lake env lean scripts/Audit.lean`, `lake env lean scripts/FullAudit.lean`, and `lake env lake comparator --config=palomar/CherryCorrection/comparator.json` in a provisioned Comparator environment.

## Attribution

The-Anh Vu-Le directed the research. OpenAI Codex developed the argument and drafted the paper, Lean sources and checks, with independent agent review. No human line-by-line verification or source-author endorsement is claimed. Repository license: Apache-2.0.

Source: V. Ferretti and D. Sankoff, *Phylogenetic invariants for more general evolutionary models*, Journal of Theoretical Biology 173 (1995), 147–162, [doi:10.1006/jtbi.1995.0052](https://doi.org/10.1006/jtbi.1995.0052).
