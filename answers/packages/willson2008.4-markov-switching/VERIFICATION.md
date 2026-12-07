# Verification

Run the following from the package directory.

    python -B checks/verify.py
    python -B checks/independent.py
    python -B checks/catalogue.py

The structural verifier compares exact rational reconstruction
against topologically ordered small networks and larger examples.
It checks unit-arc exposure in switched trees, distinct state
correlations, and the reconstructed network up to a rooted
isomorphism fixing the observations.

The independent replay enumerates the full spin emissions and
hidden update events on a singleton, a tree with an internal
observation, and networks with multiple parents or nested switches.
It checks exact normalization, symmetry and positive elimination
pivots of the hidden transition matrix, and the consecutive-site
dependence of a nonconstant emission event. It then supplies
correlations computed from the emitted spin distributions to the
decoder, which uses the off-diagonal support.
[Independent results](checks/independent-results.json)

Run the pinned formal checks from `lean/`.

    lake build
    lake env lean scripts/Audit.lean

[Lean](lean/MarkovSwitching/Main.lean) verifies incomparable parents,
switch and cut alignment rigidity, containment of every arc in a
switching, exposure of each unit arc at surviving endpoints, and the
support of the transition formula at positive laziness. The compressed
metric, the two-sign row criterion, the switch count bound, and
finite-block identification have manuscript proofs. The latter uses
the published HMM identification theorem.
[Formalization scope](lean/palomar/MarkovSwitching/formalization.yaml)

Lean, NanoDa, and verified Con-Ron accept the
[Comparator targets](lean/palomar/MarkovSwitching/comparator.json)
from the extracted [source archive](submission/palomar-submission.tar.gz).
