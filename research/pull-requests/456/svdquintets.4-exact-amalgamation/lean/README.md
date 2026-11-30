# Lean source and Palomar package

**Claimed; source reviewed, not compiled.** The four numbered manuscript results
have 17 submission targets. `scripts/targets.json` records their exact source
modules and paper labels.

- `QuintetAmalgamation/Defs.lean` and `QuartetDefs.lean` contain only the target
  definitions. The standalone Challenge copies both blocks under their original
  namespaces and imports only Mathlib.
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
checks coverage by the enforcing audit. It does not elaborate Lean.

On a machine with the pinned toolchain, the remaining validation commands are:

```sh
cd lean
lake exe cache get
lake build
lake env lean scripts/Audit.lean
lake env lake comparator --config=palomar/QuintetAmalgamation/comparator.json
```

`Audit.lean` imports every library module with proof visibility and fails on any
axiom beyond `propext`, `Classical.choice`, and `Quot.sound`. It is supplied but has
not been executed. The finite five-leaf proof uses `decide +kernel`; no native
oracle is used, and its kernel reduction has likewise not been executed. The
independent Python graph and matrix checks are documented in the main README.

Lean and Mathlib are pinned to `v4.37.0-rc1`. No external Palomar submission or
acceptance is claimed. The library and Solution contain no intentional admissions;
the 17 Challenge admissions are the intended submission goals.
