# Exact graphical checks

Follow the [verification commands](../VERIFICATION.md). The tests use only the standard library for the calculations below.

[verify.py](verify.py) enumerates unrooted binary trees by subdividing edges. It extracts quartets by graph distances and verifies the strict four-point comparisons for ordinary QDS through six taxa. Signed rational switch calculations, exact ranks of the switch matrices and the affine neighbor-joining table test the direct-weighting obstruction.

[verify_recovery.py](verify_recovery.py) compares local minimum scores to a search over every binary tree through six taxa on sampled weighted inputs. On each six-taxon topology it checks every single substitution against the strict score gap. On five taxa it exhausts the report tables for selected confidence vectors including zero entries and compares the smallest second score to the partition threshold. It verifies terminal reversals and their midpoint losses directly on graphs.

[The example](../examples/conflict.json) tests dependence on confidence, the lower bound on alternative trees, omitted reports, ties, exact fractions and input rejection. The independent tree generator computes the true optimum for the example.
