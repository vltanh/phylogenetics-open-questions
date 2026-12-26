# Lean source and Palomar package

**Claimed.** The 17 submission targets passed the pinned build, axiom audit,
and sandboxed default-kernel Comparator. `scripts/targets.json` records their exact source
modules and paper labels.

- `QuintetAmalgamation/Defs.lean` contains both blocks of target definitions.
  The standalone Challenge copies both blocks in the same order and imports
  Mathlib. `QuartetDefs.lean` re-exports the shared definitions.
- `Tree.lean` proves deletion/suppression facts and finite enumeration completeness;
  `Locality.lean` proves unrestricted, weighted, and anchored quintet locality.
- `DP.lean` proves feasibility, attainment and exact constrained optimization, with
  `WithBot NNReal` keeping infeasibility distinct from a zero score.
- `QuartetReduction.lean` proves semantic quartet incidence, rank eleven, the exact
  image and inverse, nonnegative shifts, and the explicit zero-agreement example.
- `Main.lean` imports the complete result. `palomar/QuintetAmalgamation` contains
  Challenge, matching Solution, comparator configuration, and v0.4 metadata.

From the question directory, run the source checker:

```sh
python3 lean/scripts/check_package.py
```

The check compares copied definitions and all target signatures, rejects proof
holes outside Challenge, verifies source alignment and dependency pins, and
checks coverage by the enforcing audit.

To reproduce the build and axiom audit on the pinned toolchain:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
```

`Audit.lean` imports every library module with proof visibility. Its run found
only `propext`, `Classical.choice`, and `Quot.sound`. The build checked the finite
five-leaf proof with `decide +kernel`, one check for each root split. The tracked
Comparator configuration enables NanoDa. The sandboxed local check used
a temporary configuration with NanoDa disabled.

Lean and Mathlib are pinned to `v4.37.0-rc1`. No external Palomar submission or
acceptance is claimed. The library and Solution contain no intentional admissions;
the 17 Challenge admissions are the intended submission goals.
