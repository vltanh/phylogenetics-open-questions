# Palomar package handoff

This is a prepared **draft submission package**, not a record of a completed submission.

1. Use the pinned Lean/Mathlib environment in `lean/`.
2. Run `python checks/verify.py` and `python checks/audit.py` from the question directory.
3. Run `lake exe cache get`, `lake build`, and `lake env lean scripts/Audit.lean` in `lean/`.
4. Run the Palomar comparator with
   `lean/palomar/UpperFacets/comparator.json` and the corresponding metadata file.
5. Confirm every target compares successfully and its only permitted foundational
   axioms are `propext`, `Quot.sound`, and `Classical.choice`.
6. Submit the paper, pinned project, comparator and metadata together only after that
   gate. Compilation and the comparator were not run in this session.

The six targets independently state the real upper-face weighted-point affine certificate,
normal-parameter independence, common normal value, actual objective pullback,
four-label algebra, and distinguished-coordinate preservation. Challenge imports
only Mathlib and duplicates the definitions; it does not import proof modules.

The metadata explicitly limits formal scope to these statements. The manuscript's
network-polytope consequence additionally uses its explicit hand proof of graph
realization, the four-leaf and tree-endpoint arguments, and the cited Durell–Forcey
nesting and dimension theorems. No custom
Lean axiom stands in for those published graph results.
