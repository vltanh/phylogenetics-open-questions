# A quadratic information bound for erasure-robust broadcasting

**Question:** `janson2004.2` — remove positivity of the transition matrix from the erasure conclusion in Janson–Mossel (2004), Theorem 1.2(iii).

**Status: partial mathematical result with kernel-verified finite bounds.** The general nonreversible spectral-radius case remains open in this package. The manuscript and PDF record the initial source audit.

## Result

For any positive finite prior π and any two conditionally independent finite experiments, including experiments with zero conditional probabilities,

\[
D(E\star F)\le D(E)+D(F)+7L^2D(E)D(F),\qquad L\ge\max_i\pi_i^{-1},
\]

where D is chi-square information. The proof handles a zero joint normalizer directly. It does not assume common support, channel symmetry, or a nonlinear tree contraction.

For a stationary channel M with the concrete certificate

\[
\|Mu\|_\pi^2\le r\|u\|_\pi^2\quad(\pi\cdot u=0),
\]

let C=7L². On the regular tree with b children per vertex, choose δ,γ with

\[
br(1+Cr\delta)^{b-1}\le\gamma<1.
\]

If the initial observation has information at most δ, its depth-n information is at most γⁿ times its initial information. Independent leaf retention with probability t has information exactly t(q−1). Therefore, when t(q−1)≤δ,

\[
\operatorname{TV}(P_{n,i},P_{n,j})^2\le L\gamma^n t(q-1).
\]

This gives a checkable basin and an explicit rate. For reversible chains, the standard spectral interpretation gives r=|λ₂|²; br<1 allows a positive basin and retention probability. The Lean theorem takes the quadratic and scalar certificates explicitly. The spectral theorem, continuity argument, and geometric limit are explanatory background, not claimed as additional formalized results. For nonreversible channels, r is a weighted singular-norm bound and can exceed |λ₂|².

## Contents

- `docs/paper.tex` and `docs/paper.pdf`: self-contained draft and limitations.
- `docs/theorem-map.tsv`: all eight numbered results, mapped to ten declarations.
- `lean/ErasureBasin/`: actual finite experiments, zero-normalizer algebra, global tensorization, Markov composition, erasure, and regular-tree induction.
- `lean/palomar/ErasureBasin/`: standalone Challenge, matching Solution, Comparator configuration, and `formalization.yaml`.
- `checks/certify.py`: exact rational positive-semidefinite and basin certificate checker.
- `checks/verify.py`: independent rational checks against conditional-channel probabilities.
- `checks/audit_source.py`: static source and statement synchronization audit.

The four Palomar targets are `pointwise_tensor_bound`, `tensorization`, `pairTV_square_le`, and `erasure_broadcast_bound`. The Challenge includes four intentional holes and imports independent definition modules with Mathlib as their only external dependency. The synchronizer copies the definitions and elementary construction proofs by source module. The library and Solution contain no holes or custom axiom declarations.

## Reproduce the checks

From this directory:

```sh
python3 checks/verify.py
python3 checks/certify.py checks/colouring3.json
python3 checks/audit_source.py
python3 lean/scripts/sync_challenge_defs.py --check
```

The independent exact checks passed for **1,421 experiment pairs**, including **802 with a zero joint normalizer**, and direct erased three-colouring broadcasts at depths 0–2. The sample binary-tree certificate has C=63, r=1/4, basin coefficient 4063/8000, γ=3/4, and TV²≤(3/1000)(3/4)ⁿ. This known colouring model demonstrates forbidden transitions; its reconstruction threshold is not claimed as new.

Lean is pinned to `leanprover/lean4:v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The default build and package axiom audit passed. Comparator replay from exported environments verified all four targets in Lean and Nanoda. To reproduce from a checkout with Lake-managed dependencies, run these commands from `lean/`.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/ErasureBasin/comparator.json
```

## Novelty boundary and remaining work

[Janson–Mossel (2004)](https://doi.org/10.1214/009117904000000153) gives the original question. [Gu–Polyanskiy (2023)](https://proceedings.mlr.press/v195/gu23a.html) proves local chi-square subadditivity for fully symmetric channels. The proposed contribution here is the explicit global quadratic remainder for arbitrary priors and finite experiments and its certified basin, subject to further novelty review.

[Gu's research page](https://sevenkplus.com/research.html), checked 29 November 2026, lists *Robust reconstruction on trees revisited* with Polyanskiy as “In preparation”, without a public manuscript. Its overlap cannot be assessed. No priority claim is inferred from that listing.

The principal remaining strengthening is an adapted positive quadratic form with a spectral-radius contraction certificate for arbitrary nonnormal channels, including a corresponding tensorization proof. Irregular trees and the critical equality also remain outside scope.

**Authorship and review.** The-Anh Vu-Le. AI agents drafted the mathematics, manuscript, Lean, and checks. Separate agents reviewed the algebra and source, repaired elaboration failures, and ran the verification. Review and verification took place in the repository.
