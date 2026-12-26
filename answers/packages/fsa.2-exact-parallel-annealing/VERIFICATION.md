# Verification

Run from the package directory with Python 3.10 or later.

    python -B checks/verify.py
    python -B checks/independent.py

The first command compares full exact serial and batched contractions
on coherent synthetic posteriors. It covers independent diagonals,
forced serial growth, proper subsets of circular obstructions,
infinite priorities and a process-pool run. The independent verifier
recomputes strict reachability by Warshall updates, computes extended
priorities separately, and checks complete traces on ternary arrays.
It covers a supplied anchor partition with unordered columns and
residues. It also checks interaction cycles against direct quotients
across small ordered DAGs and disjoint matchings. The recorded outputs
are [posterior examples](checks/results.json) and
[independent replay](checks/independent-results.json).

The [native fixture replay](checks/native.py) takes an absolute path to
an FSA 1.15.9 executable. It uses supplied pairwise probabilities,
disabled anchoring and refinement, and uniquely ordered accepted
weights for both disjoint diagonals and dynamic serial growth.

    python -B checks/native.py /path/to/fsa

The [recorded native output](checks/native-results.json) comes from the
Debian amd64 package with SHA-256
`fe5b2aa4210ef3a1e676108a160416106354054310d47c01d8262fefb6255bb3`.
The replay checks accepted edges in order and the precision displayed
in the executable's trace. It compares the native ratio driver with the
exact mathematical procedure on these fixtures.
[Debian amd64 package](https://deb.debian.org/debian/pool/main/f/fsa/fsa_1.15.9+dfsg-6_amd64.deb)

Run the formal checks from `lean/` with the pinned toolchain.

    lake build
    lake env lean scripts/Audit.lean

[Lean Solution](lean/palomar/FSAAnnealing/Solution.lean) verifies the
projection of positive-length precedence, equivalence of the quotient
and interaction cycle conditions, inheritance of acyclicity under
interaction subsets and under factored quotients, the extended-real
aggregate priority bound, and greedy selection under residual legality
and a strict priority gap at each state. The proof of residual legality
and the gap from the complete finite batch certificate is in the
paper, as are equality of repeated and simultaneous partition updates,
parallel work and depth bounds, and the coherent-posterior examples.
[Formalization scope](lean/palomar/FSAAnnealing/formalization.yaml)

Lean, NanoDa and verified Con-Ron accept the [Comparator targets](lean/palomar/FSAAnnealing/comparator.json)
from the extracted [standalone source archive](palomar-source.zip).
The [axiom audit](lean/scripts/Audit.lean) checks the model, the proof
module and Solution. Challenge is the Comparator statement interface.
