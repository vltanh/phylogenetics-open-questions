# Verification record

Research draft dated 29 November 2026. This record covers the strengthened joint
inverse and zero-insertion boundary, as well as the original conditional result.

## Completed checks

- Five symbolic identities from direct differentiation of the explicit PGF and its backward ODE.
- 1,620 exact rational binary inverse cases, including both silent endpoints.
- Five additional alphabet and boundary profiles, with up to four symbols.
- 84 exact evaluations of the full no-insertion PGF collision, including empty roots.
- Four invalid exact-moment inputs rejected by the reference inverse.
- Independent generator calculation: 21 cases, using the original birth, death and reset transition rules rather than the PGF formula. The cases include one through four symbols, subcritical/critical/supercritical lengths, zero substitution, zero reset coordinates, informative point-mass boundaries and silent models.
- Independent cubic length generator: symbolic derivation from the birth/death jumps and 24 matrix-exponential cases, covering subcritical, critical, supercritical, zero-deletion, zero-insertion and near-critical lengths.
- 22 full joint inverse cases, including empty roots, criticality, silent roots, zero deletion/substitution and an irrational attenuation. Four incompatible length inputs and a noninteger ancestral-count perturbation of size `10^-80` were rejected exactly.
- Zero-insertion verification: three symbolic identities; 600 complete joint binary-count laws constructed by convolution; 20,550 exact moment/full-law fibre comparisons; 300 mixed-root inverse cases; and 740 nontrivial equal-law comparisons.
- Canonical-definition and 64-target signature synchronization across 12 proof/Solution files; no substantive source proof holes, custom axioms, `unsafe` declarations or `native_decide` shortcuts.
- Official `formalization.yaml` v0.4 schema and pinned dependency validation.
- The updated paper was built with Tectonic and the text was checked for clipping.
- All 64 original target statements built on Lean `v4.37.0-rc1` and the
  pinned Mathlib. The enforcing audit checked 349 declarations and found only `propext`, `Quot.sound` and
  `Classical.choice` throughout the library. The sandboxed Comparator
  accepted all 64 Challenge/Solution targets with Lean's default kernel.

The research agent reviewed every proof module. The coordinating agent
independently checked the PGF, inverse, original generator, cubic length inverse
and joint rate/fibre reasoning, and developed the zero-insertion proofs for
independent integration review. Source review included relevant APIs in the
pinned Mathlib source. The deterministic archive and per-file manifest were
regenerated after the final source and PDF review.

## Verification scope

The local run exported the Challenge and Solution separately and set
`enable_nanoda: false` in a temporary Comparator configuration. The tracked
configuration enables NanoDa. External Palomar submission and independent
human peer review remain separate steps.

## Reproduction

The reproduction commands are in `README.md`. The Python checks independently
test generator identities, exact-moment inversion and finite count laws.
The manuscript gives the proofs and describes the mathematical background
of the finite-jet Lean results.

The positive-insertion CLI validates exact rational/algebraic identities and
integer counts, while reporting logarithmic rate values at high decimal
precision. The zero-insertion inverse and fibre classification have separate
finite-law checks; they are not exposed by that CLI. Finite-alphabet
zero-insertion comparison is explicitly restricted to nonmonochromatic roots on
both sides. The ordered-root consequence uses the published Xue–Legried–Fan
Theorem 4 on its original domain and is outside the finite-jet Lean targets.

## Concrete definition protection

`lean/palomar/TkfComposition/definitions.json` records every explicit canonical
definition in the two blocks of `Defs.lean`, the `Jet` and
`LengthJet` structures and their constructors/projections, and the SHA-256 of the
copied source. The generator and source checker enforce this inventory.
The comparator's `definition_names` list is intentionally empty: that option
identifies definitions whose bodies are left unspecified, not ordinary model
definitions. Concrete dependencies are compared transitively through the target
theorems. See the [official Lake documentation](https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/).
