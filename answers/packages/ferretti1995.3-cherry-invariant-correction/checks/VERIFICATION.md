# Verification and source scope

Checked November 30, 2026 using Lean `v4.37.0-rc1` and Mathlib `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.

## Catalogue decision: Partial

Ferretti and Sankoff (1995), p. 156, ask for two further dependencies among their four displayed quadratics, with coefficients that are quotients of polynomials in the frequency coordinates. They do not require regularity at model points. Section 4.2, p. 151, motivates deleting algebraically dependent equations but likewise imposes no such denominator condition.

This package proves that no one of the five specified cherry residuals can be eliminated by coefficients regular at chart common zeros, including normalized common zeros. That is a precise additional restriction. It also proves a missing fifth cherry invariant and positive normalized spectra satisfying the four source equations while violating the fifth. These results correct regular constraint-preserving elimination, but do not provide the two unrestricted rational-coefficient dependencies requested in the source. The literal catalogue question therefore remains unanswered by this package; its status is **Partial**, and PR #195 remains open.

Source transcription is exact: p. 155 gives the matrices `[[1-a,a],[ca,1-ca]]` with fixed `c>1`, arbitrary root distribution, six edges of the balanced rooted quartet T1 in Figure 3, and the four printed polynomials. The five positive-family statements are proved for every `c>0`, so they cover the source's `c>1` regime. The original model definitions and theorem hypotheses have not been weakened.

## Formal checks

- Full pinned build passes; integration batch **3476**, PR **195**, reports `audited` for all **28 original targets**.
- Independent Comparator accepts all 28 original signatures in separate Challenge/Solution environments with both **NanoDa** and **Lean default** kernels.
- Full transitive audit passes for **181 development declarations**, including helper definitions and Solution wrappers. Dependencies are limited to `propext`, `Classical.choice`, and `Quot.sound`. The Challenge's 28 intentional placeholders are excluded.
- All **45 original library theorem statements**, all Challenge and Solution target signatures, and the Comparator configuration are preserved against archived PR #195. Definition bodies are unchanged: the reserved helper identifier `variables` is written `«variables»`, and five definitions are explicitly noncomputable. Proof repairs use commutative-ring normalization and an explicit finite-sum summand.
- There are no proof-development admissions or project axioms. Original proof routes are preserved.

## Companion checks

SymPy and exact rational checks pass for four literal source transcriptions, 33 global syzygy instances, five Euler identities, the Jacobian determinant, the normalized section, all sixteen hidden-state witness probabilities, 120 completion roundtrips and 90 positive normalized perturbations. At `c=2`, perturbation `t=1/1000` gives `Q5=10375/384768384` while the first four equations remain zero.

The official bundled v0.4 schema, claim map, independent copied definitions, original target headers and package contents are checked by `package_check.py`. This script and the mathematical Python checker do not execute Lean; their reports distinguish those checks from the formal execution above. The updated seven-page PDF was rebuilt and all pages visually reviewed; the final TeX log has no overfull boxes, undefined references or missing characters. The deterministic ZIP and manifest verify every archived byte.

## Literature and duplicates

A refreshed search found no second canonical package for `ferretti1995.3`; the archived PR is provenance, and selection references in other packages are not independent answers. Primary-source and targeted literature searches found no verified complete published answer to the precise rational-dependency request or this specific regular-minimality correction. This is a bounded audit, not a worldwide novelty certification. The package remains unpublished and Partial.

## Reproduction

From the package root run `python checks/verify.py`, `python lean/scripts/sync_challenge_defs.py --check`, and `python checks/package_check.py --bundle`. Python requires SymPy, PyYAML and jsonschema. In `lean/`, run:

```sh
lake build
lake env lean scripts/Audit.lean
lake env lean scripts/FullAudit.lean
lake env lake comparator --config=palomar/CherryCorrection/comparator.json
```

Use the pinned dependencies and a provisioned Comparator. Build `docs/paper.tex` with LaTeX or Tectonic, inspect the PDF, and regenerate the archive afterward. No Palomar upload or registry acceptance is claimed.
