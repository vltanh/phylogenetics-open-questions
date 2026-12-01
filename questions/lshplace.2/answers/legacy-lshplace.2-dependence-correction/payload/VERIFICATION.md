# Verification record

**Review date:** November 30, 2026. **Status:** source-reviewed, uncompiled Lean draft. The user requested no compilation requirement. A successful source check is not a successful Lean build, axiom audit, Comparator run, or NanoDa run.

## Performed

```sh
python3 checks/verify.py
python3 lean/scripts/source_check.py
```

Observed output:

```text
PASS: 1984 exact CFN/likelihood checks; 1716 population placements;
5148 dependent perturbation certificates; 2288 independent path/DP checks
PASS: 21 unique theorem headers; shared definitions literal;
no library/Solution admissions
UNCOMPILED: no elaboration, kernel, executed axiom audit, Comparator or NanoDa check
```

The computational checks use exact rational arithmetic for the likelihood dominance and finite CFN correlation examples. For placement they independently traverse paths in finite trees and compare the result with the two-pass message implementation; they do not simply call the same recurrence twice. Perturbation tests give all leaf correlations simultaneous errors inside the declared common radius and check that any accepted edge is true. These errors need not be independent. Ordinary floating-point tolerances are used for the tree tests.

The source check compares all 21 statement headers and the shared definition block literally. It scans the proof library and Solution for `sorry`, `admit`, `sorryAx`, `axiom`, and `constant`; the only intentional proof holes are the 21 Challenge statements. It also checks the Comparator target list for equality and uniqueness. This is a source-level assurance only.

The manuscript was compiled with `pdflatex`, and all five pages were visually reviewed. No overfull box or unresolved reference warning remained. Underfull boxes caused by the wide declaration map are cosmetic. The last bibliography entry was kept on page five rather than left alone on a sixth page.

## Pinned environment

| Component | Pin |
| --- | --- |
| Lean | `leanprover/lean4:v4.37.0-rc1` |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| Manifest | `lean/lake-manifest.json` |
| Intended permitted axioms | `propext`, `Quot.sound`, `Classical.choice` |

The exact Mathlib source at this pin was consulted for proof API review. The actual axiom dependencies remain unmeasured until the audit is executed.

## Prepared but not executed

The following are the intended verification commands, not a record of passing runs:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/LSHDependence/comparator.json
```

The enforcing audit script inspects the declared results and imported local modules, rejects nonstandard axioms, and checks that proof libraries do not depend on the Challenge's `sorryAx`. Comparator additionally compares the independent interfaces and requests NanoDa via its configuration. No successful result from either tool is asserted.

## Rebuilding interfaces and paper

```sh
python3 lean/scripts/sync_interfaces.py
python3 lean/scripts/source_check.py
cd docs
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```

The synchronization script regenerates Challenge, Solution, and the target configuration from the library declarations. It is not allowed to replace a substantive theorem with a different statement unnoticed: review the generated source diff and rerun the statement check after changes.

## Limits that matter

No human expert has checked the work line by line. Mathematical review and model-assisted source review may miss errors. The local-coordinate statements faithfully match the paper; the graph reduction, probabilistic concentration theorem, and runtime bound have the explicit hand/citation boundaries listed in [CLAIM_MAP.md](CLAIM_MAP.md). The draft should not be described as kernel-verified before the pending commands succeed.
