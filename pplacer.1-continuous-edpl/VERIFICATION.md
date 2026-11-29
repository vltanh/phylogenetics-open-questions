# Verification record

## Completed checks

- Exact rational implementation check: `python3 checks/verify.py` passed 510 independently constructed tree/path comparisons and the sharp single-edge example.
- The single-edge CLI example returned unnormalized expectation `2`, midpoint expectation `0`, and normalized EDPL `1/3` for a length-six uniformly occupied edge.
- `python3 lean/scripts/sync_challenge.py --check` passed. It compares the Challenge's copied definitions and every Challenge/Solution statement with the library source.
- The five-page manuscript compiled twice with all references resolved. Every rendered page was inspected; no overfull boxes, clipping, or unresolved references remained.

## Lean verification completed

At commit `64bb4aef7f5bebd900a2979712ad6298e391f6c7`, the isolated [CI job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46269926394/job/141368315043) successfully built the complete proof library, Challenge, and Solution with Lean and Mathlib `v4.37.0-rc1`. The enforcing `Lean.collectAxioms` audit passed for **137 library/Solution declarations**, including every exported Palomar target. It rejects every axiom outside `propext`, `Classical.choice`, and `Quot.sound`.

The same job passed the 510 exact rational checks and the Challenge/Solution statement-alignment check. The library and Solution have no `sorry`, `admit`, or custom axiom. Challenge placeholders are deliberate, as required for a Palomar statement file; the Challenge is excluded from the proof-dependency audit.

These successful kernel and audit checks are distinct from the external comparator gate below. The overall CI job has not yet passed that final gate.

## Comparator environment

The comparator remains pending. The CI job above installed bubblewrap, but its comparator step stopped before comparison because `nanoda_bin` was missing from the runner. Installing a pinned NanoDa binary is the next setup step; NanoDa and sandboxing remain enabled in the configuration.

The local environment also rejected a basic bubblewrap network-namespace check with `Failed to create NETLINK_ROUTE socket: Operation not permitted`; sandbox restrictions were not disabled. The Challenge, Solution, matching-definition/statement script, and comparator configuration are included. No Palomar submission has been made.

## PDF environment

The container's system format registry and default font map were absent. The successful local build reused an existing pdflatex format read-only and explicitly loaded installed Latin Modern, Computer Modern, and AMS symbol maps. These are environment workarounds, not source requirements. A standard TeX Live installation can use `latexmk -pdf paper.tex` inside `docs/`.
