# When gluing small CFN sunlets destroys the Gorenstein property

**Catalogue question: `cummings2024.5`. Status: Claimed (negative answer).**

The exclusion in Cummings, Hollering and Manon's Gorenstein gluing proposition is necessary. Joining the pendant port adjacent to the reticulation of a five-sunlet to a nonreticulation port of a four-sunlet gives a **seven-leaf, normal Cohen–Macaulay, non-Gorenstein CFN network ring**.

The result extends to every direct tree gluing of four- and five-sunlet blocks. No bound on the number of blocks is imposed. Standalone trivalent connector blocks and larger sunlets are outside this classification.

## Complete classification in this class

A port is *special* when it is the reticulation-adjacent port of a five-sunlet; every other port is *balanced*. Their published canonical bidegrees are `(2,4)` and `(3,3)` respectively. Let `D` be the gluing edges whose endpoint kinds differ. Delete `D`, let `L` be the number of unglued ports, and let `c` count the remaining components containing an unglued port.

| Gluing pattern | Gorenstein? | First canonical degree | Dimension in that degree |
| --- | --- | ---: | ---: |
| No mismatched edge | Yes | 6 | 1 |
| At least one mismatched edge | No | 7 | `2^(L−c) ≥ 32` |

For a semidirected graph that admits a phylogenetic rooting, special–special gluing is impossible: its bridge would need to point away from both reticulation endpoints. Consequently the criterion becomes **Gorenstein exactly when no five-sunlet special port is glued**.

For the seven-leaf example the first canonical dimension is 32. An independent exact calculation gives

\[
H(t)=\frac{1+49t+675t^2+3475t^3+7630t^4+7534t^5+3310t^6+590t^7+32t^8}{(1-t)^{15}}.
\]

The nonsymmetric numerator supplies a second certificate. The paper does not infer failure of the original ring's Gorenstein property merely from failure in a degeneration: it uses the preserved Hilbert function, Cohen–Macaulayness, and canonical Hilbert reciprocity.

## Paper and proof

- [Manuscript](docs/paper.pdf) and [LaTeX source](docs/paper.tex): full proof, precise scope, and a diagram of the counterexample.
- [Selection audit](docs/SELECTION_AUDIT.md): repository, history, branches, PRs, and literature exclusions.
- [Prior-work record](docs/PRIOR_WORK.md): source claims and what is new here.
- [Formal correspondence](docs/FORMAL_SCOPE.md): definitions, statements, and external algebraic identifications.

The normal toric degenerations, their canonical degrees, and normality/Cohen–Macaulayness of the gluing are credited to the source paper. The new work is the converse gluing criterion and the exact first canonical count. The proof counts actual even binary port patterns, including components with no external leaves.

## Lean status

**42 kernel-checked Lean targets.** The supplied proof library and independent Solution have no admissions or custom axioms. Their 42 submission targets cover finite-ray degree reduction, exact port constraints, constructive tree-incidence solving, actual boundary-assignment cardinalities, the full forest count, leafless-component parity, and the additive principal/nonprincipal argument.

The source's coordinate-ring identification, normal toric canonical-module theorem, and canonical Hilbert reciprocity are cited mathematical inputs. The manuscript uses these results to connect the elementary Lean proofs to the CFN coordinate ring. Both Lean proof copies passed their axiom audits using only `propext`, `Quot.sound`, and `Classical.choice`. All 42 targets passed local Comparator with the default Lean kernel. The bundled configuration enables NanoDa for environments where it is installed.

The explicit Hilbert series is an independently computed certificate; the Lean coefficient check is not advertised as a theorem identifying an actual ring's Hilbert series.

## Reproduction

```sh
python checks/parity.py
python checks/hilbert.py
python lean/scripts/sync_interfaces.py --check
python checks/verify_package.py
python checks/build_submission.py
```

The mathematical checks use exact arithmetic. The parity script solves 421 actual binary linear systems independently of the component formula, including 119 direct enumerations of even block patterns and two examples with leafless components. The Hilbert script uses SymPy; no floating-point rank decisions are used.

To reproduce the Lean build and axiom audit, run

```sh
cd lean
lake exe cache get
lake build
lake env lean -j1 scripts/Audit.lean
```

The project uses Lean `v4.37.0-rc1` and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Challenge imports only Mathlib and has its own copied definitions. The Solution independently contains all definitions and proofs; it does not import the Challenge. The sync script checks source equality and all signatures.

## Package

[Submission instructions](submission/README.md), [submission archive](submission/submission.zip), and [checksums](submission/SHA256SUMS) provide a prepared Palomar package. The repository project path is `drafts/cummings2024.5-gorenstein-gluing/lean`. The comparator configuration is `palomar/GorensteinGluing/comparator.json`.

The manuscript and all supplied code are research drafts prepared by OpenAI agents for repository review. No human authorship, original-author endorsement, or exhaustive novelty certification is asserted.
