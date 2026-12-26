# Verification record

## Native Lean

The mathematical library was compiled with the pinned Lean `4.37.0-rc1` binary, `autoImplicit=false`, and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. All 15 library modules and the umbrella entry point passed, including the explicit count-law bridge, arbitrary binary stems, weighted infinite expectations, complete topology normalization, geometric-law moments, actual-model time inverse, and uniqueness.

The standalone Challenge and all 16 Solution wrappers compile. Only the Challenge contains intentional proof holes. `lean/scripts/Audit.lean` reports exactly the allowed standard axioms `propext`, `Classical.choice`, and `Quot.sound` for every target. No additional axioms or `sorryAx` occur in the Solution dependencies.

## Independent computations and statement alignment

`python3 checks/check_formula.py` passes 20 exact genealogy/terminal cases, an exact weighted random-stem mixture, and 20 numerical inverse examples. The exact check builds colored gene trees and counts selected triples through lowest common ancestors; it does not use the Lean topology-count recursion as its evaluator.

`python3 lean/scripts/sync_challenge.py --check` confirms all 16 Challenge/Solution statements against the library, verifies the shared definition-module boundary, and checks absence of library/Solution proof holes. The shared modules are `ModelDefs`, `AlgebraDefs`, and `RateDefs`. They contain definitions and the normalization obligations of probability-law constructors, but no named research-result theorems.

## Comparator: accepted, including both kernels

The clean sandboxed [GitHub Actions run 46281869933](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46281869933/job/141405650337)
accepted all 16 targets at commit `03f0ec8d5c403a346c815b017405b0641d84f062`.
The full [machine-readable report](docs/comparator-ci-report.json) records
`sandboxed: true`, successful statement equality and permitted-axiom checks,
and successful `Lean default` and `nanoda` kernel checks. Comparator built
and exported both sides from a checkout without a restored project proof cache.

An earlier local attempt stopped at the NETLINK_ROUTE sandbox restriction;
its skipped stages were not counted as verification. The successful CI run
uses the required bubblewrap sandbox without disabling any protection.
The package is ready for submission; no Palomar submission or acceptance is claimed.

## Paper and provenance

The LaTeX paper presents five numbered results with an explicit theorem map. It distinguishes the published count law from a continuous-time construction, and pooled rooted triples from both the original survival-conditioned uniform-sampling inverse and full unrooted-quartet analysis. It acknowledges the 2021 consistency/expected-count work and the different 2025 CASTLES-Pro observation model.

The final seven-page PDF was rendered and visually reviewed page by page. No clipping or overlap was found; the final LaTeX build reports no warnings or overfull boxes. This is an AI-assisted, self-assessed draft. No independent human review, source-author endorsement, publication, Palomar submission, or acceptance is claimed.
