# Verification

Run from the package directory with Python 3.10 or later.

    python -B checks/check.py
    python -B checks/independent.py

The full-cube oracle enumerates connected vertex sets and checks
the returned phase, dosage constraints, tree connectivity and
total substitutions. Its fixtures include large decomposable
haploid and diploid matrices.

The independent oracle enumerates labeled binary tree topologies.
For each site it checks the permitted haploid or diploid assignments
and applies Fitch parsimony. It checks both mutation conventions,
small missing-data matrices, complementary and repeated splits, and
matrices with invariant sites. Exhaustive two-site assignments check
whether the full gamete set can occur in one completion.
[Independent results](checks/independent-results.json)

Run the formal checks from `lean/` with the pinned toolchain.

    lake build
    lake env lean scripts/Audit.lean

[Lean](lean/HomoplasyCompletion/Main.lean) verifies the row-mask
recurrence, extension of a compatible two-site assignment given a
feasible baseline, bounded conflict witnesses, phase gluing, sitewise
Hamming additivity, and restriction of terminal feasibility. The
optimality theorem assumes complete-data cost decomposition and
locality of the block objectives. The paper checks those hypotheses
using the complete-data Buneman result and treats the mandatory-site
penalty, cube search, weighted lifting and fixed-parameter bound.
[Formalization scope](lean/palomar/HomoplasyCompletion/formalization.yaml)

Lean, NanoDa, and verified Con-Ron accept the
[Comparator targets](lean/palomar/HomoplasyCompletion/comparator.json)
from the extracted [source archive](submission/palomar-submission.tar.gz).
The [axiom audit](lean/scripts/Audit.lean) checks the definitions,
proof module and Solution. Challenge is the Comparator statement
interface.
