# Verification record

## Completed checks

- Exact rational implementation check: `python3 checks/verify.py` passed 510 independently constructed tree/path comparisons and the sharp single-edge example.
- The single-edge CLI example returned unnormalized expectation `2`, midpoint expectation `0`, and normalized EDPL `1/3` for a length-six uniformly occupied edge.
- `python3 lean/scripts/sync_challenge.py --check` passed. It compares the Challenge's copied definitions and every Challenge/Solution statement with the library source.
- The five-page manuscript compiled twice with all references resolved. Every rendered page was inspected; no overfull boxes, clipping, or unresolved references remained.

## Lean verification pending

At this development snapshot the proof files have **not yet passed a Lean build**. The local shared execution environment could not complete dependency imports reliably under its resource pressure. A scoped CI build is being used to obtain isolated compiler diagnostics. This file must be updated with the successful build and axiom audit before the package is described as verified.

The library and Solution contain no intentional `sorry`, `admit`, or custom axiom. Challenge placeholders are deliberate, as required for a Palomar statement file. Absence of placeholders is not itself a successful verification claim.

## Comparator environment

The configured comparator requires its usual sandbox support. The local environment rejected a basic bubblewrap network-namespace check with `Failed to create NETLINK_ROUTE socket: Operation not permitted`; sandbox restrictions were not disabled. The Challenge, Solution, matching-definition/statement script, and comparator configuration are included for a supported runner. No Palomar submission has been made.

## PDF environment

The container's system format registry and default font map were absent. The successful local build reused an existing pdflatex format read-only and explicitly loaded installed Latin Modern, Computer Modern, and AMS symbol maps. These are environment workarounds, not source requirements. A standard TeX Live installation can use `latexmk -pdf paper.tex` inside `docs/`.
