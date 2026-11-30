# Palomar submission bundle

Project path: `fischer2018.4-multistate-parsimony-uniqueness/lean`.

| Purpose | File |
| --- | --- |
| Standalone statements and definitions | `palomar/MultistateParsimony/Challenge.lean` |
| Standalone proof draft | `palomar/MultistateParsimony/Solution.lean` |
| Exact 46-target comparison configuration | `palomar/MultistateParsimony/comparator.json` |
| Registry metadata | `palomar/MultistateParsimony/formalization.yaml` |
| Toolchain | `lean-toolchain` |
| Immutable dependency revisions | `lake-manifest.json` |
| Prepared axiom audit | `scripts/Audit.lean` |

Both standalone modules import only Mathlib. Definitions are copied verbatim
from `MultistateParsimony/Defs.lean`. The Solution contains full proof text,
including its helpers. The Challenge has one deliberate hole per target.
There are no intended proof holes in the library or Solution.

The `review.status` in metadata is `unchecked`: source review and independent
Python checks do not establish Lean or Comparator acceptance. The configured
allowed axioms are `propext`, `Quot.sound`, and `Classical.choice`; the actual
dependency audit remains unrun. NanoDa is requested by the Comparator config,
but no NanoDa run or receipt exists.

## Completed non-compilation checks

```sh
python3 checks/verify.py
python3 checks/verify_multicut.py
python3 lean/scripts/sync_submission.py
```

The registry metadata was validated against the official v0.4 JSON schema.
The manuscript was built with `latexmk` and visually inspected.

## Commands prepared for later formal validation

These commands have **not** been run as part of this draft:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/MultistateParsimony/comparator.json
```

Comparator and its required sandbox support must be available in the submission
environment. Successful execution and statement/axiom review are still needed
before describing the package as formally verified. No external submission was
made. Do not replace the disclosed representation assumptions with an
unconditional primitive-graph theorem claim in submission metadata. The final
formal target uses exact minimum-cut scores and structural split/rank premises;
local score facts and the five-taxon endpoint are proved in the draft.
