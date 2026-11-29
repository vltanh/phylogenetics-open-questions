# Verification record

## Native Lean

The mathematical library was compiled with the pinned Lean `4.37.0-rc1` binary, `autoImplicit=false`, and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All 15 library modules and the umbrella entry point passed, including the explicit count-law bridge, arbitrary binary stems, weighted infinite expectations, complete topology normalization, geometric-law moments, actual-model time inverse, and uniqueness.

The standalone Challenge and all 16 Solution wrappers compile. Only the Challenge contains intentional proof holes. `lean/scripts/Audit.lean` reports exactly the allowed standard axioms `propext`, `Classical.choice`, and `Quot.sound` for every target. No additional axioms or `sorryAx` occur in the Solution dependencies.

## Independent computations and statement alignment

`python3 checks/check_formula.py` passes 20 exact genealogy/terminal cases, an exact weighted random-stem mixture, and 20 numerical inverse examples. The exact check builds colored gene trees and counts selected triples through lowest common ancestors; it does not use the Lean topology-count recursion as its evaluator.

`python3 lean/scripts/sync_challenge.py --check` confirms all 16 Challenge/Solution statements against the library, verifies the shared definition-module boundary, and checks absence of library/Solution proof holes. The shared modules are `ModelDefs`, `AlgebraDefs`, and `RateDefs`. They contain definitions and the normalization obligations of probability-law constructors, but no named research-result theorems.

## Comparator status

The package-specific command was attempted with the official toolchain binaries, including `nanoda_bin`, on `PATH`:

```bash
lake comparator --config=palomar/GDLPooled/comparator.json --json
```

Comparator reported `sandboxed: true`. Dependency resolution succeeded. Building the Challenge failed before theorem comparison with:

```text
bwrap: loopback: Failed to create NETLINK_ROUTE socket: Operation not permitted
```

Statement comparison, the Comparator axiom check, Lean-default kernel verification, and NanoDa verification were **skipped**. Native Lean compilation and the separate native axiom audit succeeded, but a successful sandboxed Comparator result is not claimed. No namespace or sandbox restriction was bypassed. A supported runner must rerun the command before treating this as a successful Comparator submission.

## Paper and provenance

The LaTeX paper presents five numbered results with an explicit theorem map. It distinguishes the published count law from a continuous-time construction, and pooled rooted triples from both the original survival-conditioned uniform-sampling inverse and full unrooted-quartet analysis. It acknowledges the 2021 consistency/expected-count work and the different 2025 CASTLES-Pro observation model.

The final seven-page PDF was rendered and visually reviewed page by page. No clipping or overlap was found; the final LaTeX build reports no warnings or overfull boxes. This is an AI-assisted, self-assessed draft. No independent human review, source-author endorsement, publication, Palomar submission, or acceptance is claimed.
