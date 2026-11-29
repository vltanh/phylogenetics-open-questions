# Verification record

Date: 29 November 2026.

All project library modules and the independent Palomar Challenge/Solution compiled
with Lean `v4.37.0-rc1` and pinned Mathlib revision
`31ce06eaadf4a200c0e1407c5f10953cf606b8f8`.
The Challenge contains its 35 deliberate proof placeholders; the library and
Solution contain none and add no axioms.

The [axiom audit](axiom-audit.txt) checks 42 declarations. Every reported
dependency is one of `propext`, `Classical.choice`, and `Quot.sound`.
The source synchronization check passed for all 35 public Challenge statements
and their proof-independent shared definition closure.

`python3 checks/verify.py` passed: 714 exact moment/rule cases, six basis emissions, evaluator-call bounds, normalization, observation inversion, variance effects and distinct probability laws.
The Python implementation is separately checked reference code, not a verified
extraction of the Lean development.

The draft PDF was built twice from its source and every page visually reviewed.
The numbered paper results were checked against the Lean declarations, including
an independent review by another research agent. No external human review is claimed.

The enclosing PR runs fresh project builds and the sandboxed Palomar comparator
with Lean and NanoDa. That comparison reuses only the pinned dependency cache;
project modules and Lake configuration artifacts are rebuilt. This is not a
claim of a comparator run with an entirely absent `.lake` directory. Check the
PR's current CI status and retained JSON report for the outcome. No local
sandboxed Comparator success is asserted here.

To run the comparator from `lean/` in a supported sandbox environment:

```sh
lake comparator --config=palomar/InheritanceMoments/comparator.json --json
```
