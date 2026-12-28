# Reversible SNAP and partial stepwise addition for phylogenetic search

A six-taxon example shows how an unrestricted SNAP reconnection can lose every centre needed for its reverse. Sampling a legal marked centre together with its reconnection gives a symmetric proposal. A count-and-draw recurrence samples this pair for node and branch centres at every integer depth. An exact enumeration version also handles evolutionary radii on length-labelled trees with a reversible internal-length transport.

The PSA proposal uses the same ordered pluck trace in both directions. Induced subtrees recover its unique insertion sequence, so score-guided reattachments and state-dependent plucking can be corrected without summing over orders. Boundary cost vectors give exact SNAP and PSA scoring for maximum parsimony.

- [Manuscript](docs/paper.pdf) · [TeX](docs/paper.tex) · [Research audit](docs/RESEARCH.md)
- [Exact rational checks](checks/verify.py) · [Palomar correspondence](SUBMISSION.md)
- [Standalone archive](submission.zip) · [SHA-256](submission.zip.sha256)

From this directory, run the exact checks and pinned Lean build.

    python -B checks/verify.py
    (cd lean && lake build && lake env lean scripts/Audit.lean)

The executable verifies counting, symmetry, local parsimony and PSA trace balance on synthetic trees. Lean proves the finite legality, counting, capacity, normalization, balance and minimum-cost identities. The manuscript supplies the labelled tree geometry, exact draws and metric-length transport.
