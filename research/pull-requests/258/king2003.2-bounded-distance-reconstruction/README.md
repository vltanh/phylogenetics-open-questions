# Bounded-distance reconstruction below 4g

**Catalogue status: Claimed.** This draft answers `king2003.2`: can the
subquadratic bounded-distance reconstruction threshold be smaller than `4g`?
The algorithm works at `τ ≥ (2+ε)g` for every fixed `ε > 0`; choosing
`0 < ε < 2` gives a threshold below `4g`. An explicit indistinguishable
family also rules out every universal leading coefficient strictly below two.

## Result

For an unrooted binary phylogenetic tree with `n ≥ 2` known leaf labels,
unknown internal vertices and real edge lengths in `[1,a]`, let `g` be the
original King–Zhang–Zhou edge-depth. An oracle returns an exact leaf distance
when it is at most `τ`, and an undefined answer otherwise.

Set `r = ετ / [4(2+ε)]`. The algorithm constructs a greedy leaf cover,
reconstructs its center tree, determines every omitted leaf's attachment by
a minimum of visible three-point scores, and reconstructs each attachment
fiber independently. Its time and query bounds are

```
O(nm + n log n),  m ≤ min(n, 2 + 2W/r),
O(((2+ε)/ε) a n²/τ + n log n),  W = total original edge length.
```

For fixed `ε`, the bound is subquadratic when `τ/a → ∞`. In particular,
`ε=1` gives the requested improvement to `τ ≥ 3g`. No knowledge of `g`
or `a` is required by the algorithm. The time model counts real arithmetic,
comparisons and oracle calls at unit cost.

The main new lemma is `g(T|C) ≤ g(T)+2r` for any `r`-cover of the original
leaves. The proof handles edges crossing the radius and suppression of
degree-two vertices. All noncenter leaves attached at the same skeleton
point have pairwise distances at most `2r`; every needed fiber query is exact.

Four complete binary blobs of height `h` attached to a unit quartet give
`n=4·2^h` and `g=h+2`. Different quartets have identical complete bounded
tables for `τ<2g−2`. Thus any fixed coefficient below two fails even with
unit weights, growing cutoffs and unlimited queries. The endpoint `τ=2g`
and noisy restricted-oracle extensions remain separate extensions; they are
not needed to answer the catalogue question.

## Contents and validation

- `docs/paper.tex` and `docs/paper.pdf`: complete draft and proofs.
- `lean/BoundedReconstruction/`: definitions and complete proof source.
- `lean/palomar/BoundedReconstruction/`: twelve independent Challenge/Solution
  targets, comparator configuration and v0.4 metadata.
- `checks/verify.py` and `checks/verification.json`: independent exact-rational
  graph implementation and its recorded results.
- `docs/AUDIT.md`: independent source and mathematical review.
- `docs/SELECTION.md`, `docs/RESEARCH_CHECKPOINT.md` and `docs/LOWER_BOUND.md`:
  provenance, screened routes, and the explicit obstruction's graph proof.

The checker recovered every weighted split and every leaf distance in
326 complete reconstructions. It also checked 930 arbitrary center
restrictions, 737 projections, 267 tied minima, 59 singleton-cover
augmentations, 414 singleton fibers and 48 instances at `τ=3g`.
Eighteen literal quartet-blob trees through height five checked 32,382 path
formulas and six complete three-way oracle equalities. These finite checks
are implementation tests; the theorems are for all sizes.

**The checker is a transparent reference verifier.** Its skeleton rescan and
fiber insertion are deliberately simple, slower routines. The asymptotic
algorithm uses the credited quadratic bounded routine of King–Zhang–Zhou
and the exact `O(b log b)` reconstruction routine of Hein; the checker is
not advertised as an optimized implementation or performance benchmark.

## Formal scope and handoff

Lean is **source-reviewed and uncompiled**. No Lean, Lake, kernel axiom audit,
Comparator or NanoDa invocation is claimed. Proof admissions occur only in
the intentional standalone Challenge. The solution library contains no
custom axioms, `sorry`, `admit`, `unsafe`, or `native_decide`.

The upper proof uses the standard finite rooted ancestor meet-order and
strictly increasing real depths; distance is derived from lowest common
ancestors. It proves the radius-crossing branch bound, visible projection
minimum, exact minimizer location, gate/fiber formulas, distance reassembly,
and threshold/resource arithmetic. It does not assume those conclusions as
certificate fields. The leaf set separately includes a taxon used as the root.

The graph/ancestor-order interpretation, rerooting, suppression, binary
attachment-degree argument, tour packing and implementation cost accounting
are explicit paper arguments. Published reconstruction subroutines are
credited external background, not new Lean axioms. The lower proof establishes
indistinguishability from explicit recursive path-distance formulas at every
height; its elementary graph realization and `g=h+2` table are proved in
`docs/LOWER_BOUND.md`. No general graph-library realization or executable
program refinement is claimed.

Run the non-Lean checks from this directory:

```bash
python checks/verify.py
python checks/source_audit.py
python lean/scripts/sync_challenge_defs.py --check
```

The project pins Lean `v4.37.0-rc1` and Mathlib commit
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Palomar coordinates are the
`lean` project, `BoundedReconstruction.Challenge` and
`BoundedReconstruction.Solution`, with configuration at
`lean/palomar/BoundedReconstruction/comparator.json`.
The package is prepared for submission; no external submission or human
endorsement has been made.

## Primary sources

- King, Zhang and Zhou, SODA 2003, pp. 444–453:
  [original paper](https://csaws.cs.technion.ac.il/~moran/COURSES/papers/king%26ZZ-soda03.pdf).
  Theorem numbering follows this version; the longer
  [HP technical report](https://shiftleft.com/mirrors/www.hpl.hp.com/techreports/2002/HPL-2002-267.pdf)
  has different numbering.
- Hein, *An optimal algorithm to reconstruct trees from additive distance
  data*, Bulletin of Mathematical Biology 51(5), 597–603 (1989):
  [DOI](https://doi.org/10.1007/BF02459968).
- Kannan, Lawler and Warnow, *Determining the evolutionary tree using
  experiments*, Journal of Algorithms 21(1), 26–50 (1996):
  [DOI](https://doi.org/10.1006/jagm.1996.0035).
