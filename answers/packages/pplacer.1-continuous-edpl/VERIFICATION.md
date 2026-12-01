# Verification record

## Completed checks

- Exact rational implementation check: `python3 checks/verify.py` passed 510 independently constructed tree/path comparisons and the sharp single-edge example.
- The single-edge CLI example returned unnormalized expectation `2`, midpoint expectation `0`, and normalized EDPL `1/3` for a length-six uniformly occupied edge.
- `python3 lean/scripts/sync_challenge.py --check` passed. It compares the Challenge's copied definitions and every Challenge/Solution statement with the library source.
- The five-page manuscript compiled twice with all references resolved. Every rendered page was inspected; no overfull boxes, clipping, or unresolved references remained.

## Lean verification completed

The complete [CI job](https://github.com/vltanh/phylogenetics-open-questions/actions/runs/46271054693/job/141371827609) passed for branch commit `f7baef539fd876532e964b7886136d6951396e1a` (PR merge checkout `8e5131579e0a18a2138ed933981fde4e9157bcff`). It built the complete proof library, Challenge, and Solution with Lean and Mathlib `v4.37.0-rc1`. The enforcing `Lean.collectAxioms` audit passed for **137 library/Solution declarations**, including every exported Palomar target. It rejects every axiom outside `propext`, `Classical.choice`, and `Quot.sound`.

The same job passed the 510 exact rational checks and the Challenge/Solution statement-alignment check. The library and Solution have no `sorry`, `admit`, or custom axiom. Challenge placeholders are deliberate, as required for a Palomar statement file; the Challenge is excluded from the proof-dependency audit.

## Comparator completed

The same CI job ran `lake comparator --config palomar/ContinuousEDPL/comparator.json` with bubblewrap sandboxing and the independent NanoDa checker enabled. Both NanoDa and Lean's default kernel accepted the solution; the comparator returned **`Your solution is okay!`**. All seven configured theorem statements were checked against the independently defined Challenge.

The workflow builds NanoDa **0.4.31**, pinned to `8de7e0c4ed3052745a7f8725164efd9e76d84c56`, with Rust **1.90.0** and `cargo build --release --locked`. This is the NanoDa revision pinned by the [Lean v4.37.0-rc1 release source](https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/CMakeLists.txt); its parser supports the bundled export format 3.1.0. Neither the sandbox nor the external checker was disabled. The [reproduction workflow](https://github.com/vltanh/phylogenetics-open-questions/blob/2b251263fd852bebe337fac1150d232635b4c5f3/.github/workflows/placement-theory.yml) contains the exact setup.

The Palomar package is ready for submission. No Palomar submission has been made, and no independent human review is claimed.

## PDF environment

The container's system format registry and default font map were absent. The successful local build reused an existing pdflatex format read-only and explicitly loaded installed Latin Modern, Computer Modern, and AMS symbol maps. These are environment workarounds, not source requirements. A standard TeX Live installation can use `latexmk -pdf paper.tex` inside `docs/`.
