# Verification

Run from the package directory with Python 3.10 or later.

    python -B checks/verify.py
    python -B checks/independent.py

The reference checks the closure moments, exact normalizers on
labeled tree spaces, mixed-taxon move ratios, the rooted common
outgroup reduction and the equal-weight reversal.

The independent oracle constructs the split space by enumerating
rooted hierarchies relative to a fixed outgroup. It obtains
restricted splits directly by intersecting the sides of full-tree
edge splits with each observation's leaf set. The exact comparisons
cover sparse leaf IDs, small and near-uniform rational weights,
uninformative three-leaf restrictions, local optimality and the
six-leaf likelihood reversal.
[Independent results](checks/independent-results.json)

Run the pinned formal checks from `lean/`.

    lake build
    lake env lean scripts/Audit.lean

[Lean](lean/RFSearch/Main.lean) verifies the Lagrange closure,
branch-state recursion, central cut factorization and scaled NNI
difference. It also verifies the occupied-region predicate, the
split-based likelihood ratio, finite strict ascent and the reversal
inequality. The manuscript connects the abstract branch states to
binary tree cuts and proves the restriction mapping, rooted
reduction and arithmetic complexity.
[Formalization scope](lean/palomar/RFSearch/formalization.yaml)

Lean, NanoDa, and verified Con-Ron accept the
[Comparator targets](lean/palomar/RFSearch/comparator.json) from the
extracted [source archive](submission.zip). The
[axiom audit](lean/scripts/Audit.lean) checks the definitions and
Solution. Challenge is the Comparator statement interface.
