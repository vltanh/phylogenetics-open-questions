# Displayed-tree assignment

The library uses Lean v4.37.0-rc1 and Mathlib commit `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. Run the following from this directory.

```sh
python3 -B scripts/sync.py --check
lake build
lake env lean -DwarningAsError=true scripts/Audit.lean
```

[Challenge](palomar/DisplayedAssignment/Challenge.lean) imports only definitions and declares statement placeholders. [Solution](palomar/DisplayedAssignment/Solution.lean) imports the proof library. The [Comparator configuration](palomar/DisplayedAssignment/comparator.json) and [alignment](palomar/DisplayedAssignment/formalization.yaml) use the same target order. The kernel audit calls `collectAxioms` for the declarations from each library module and Solution and requires all named targets.

The marker theorem uses the local edge witness condition. Global assignment optimizes over finite orientation and hypothesis sets. The likelihood results work with an ordered set of conditional states, a deterministic site report, and independent sites. The confidence and triplet tests use distinct statistical models. Graph realization, runtime bounds, and the interpretation of the models appear in the companion manuscript.
