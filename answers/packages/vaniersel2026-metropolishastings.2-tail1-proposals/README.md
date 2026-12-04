# Four-slot Tail1 proposals and their endpoint multiplicities

This package addresses `vaniersel2026-metropolishastings.2`. The four directions correspond to two incidence slots at the old parent and two at the other child of the moved tree vertex. After rejection of the null triangle target, each valid Tail1 descriptor occupies exactly one slot and has a unique reverse descriptor of equal probability.

A destination can have two such descriptors even with all internal labels fixed. The paper proves a sharp upper bound of two, gives a three-leaf tree example and a reticulation example, and derives the quotient Hastings correction after taking all descriptor counts into account.

- [Paper](docs/paper.pdf) and [TeX source](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md)
- [Proposal and transition code](checks/tail1.py) and [independent checks](checks/verify.py)
- [Lean definitions](lean/TailOneProposals/Defs.lean) and [draft theorem statements](lean/TailOneProposals/Main.lean)
- [Standalone Palomar source archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Run `python checks/verify.py` from the package root. The checker enumerates 4,127 topologically labelled planted binary networks, with up to four leaves and two reticulations and at most five leaves plus reticulations. It compares all 76,796 valid descriptors with the original delete/subdivide distance test, checks all 52,160 off-diagonal labelled destinations and their inverse counts, and verifies a quotient example with nontrivial automorphisms.

The Python proposal code accepts directed integer-labelled edges. `Network.slots(moving)` lists the four candidate descriptors, and `Network.apply(move)` returns a valid new network or a rejection. `Network.descriptors_to(after)` returns all valid descriptors for a known labelled destination. The Lean package contains six unfinished theorem proofs. Lean elaboration and Comparator execution were deferred.
