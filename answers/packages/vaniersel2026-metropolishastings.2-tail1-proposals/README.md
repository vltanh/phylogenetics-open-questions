# Four-slot Tail1 proposals and endpoint multiplicities

Research draft for [vaniersel2026-metropolishastings.2](../../../questions/vaniersel2026-metropolishastings.2.json).

For a planted binary network, a moving arc and one of four slots give equal proposal mass to each valid non-null distance-one tail descriptor. An involution pairs each descriptor with its reverse. Distinct descriptors can reach the same fully labelled destination, with sharp multiplicity two. Aggregating the symmetric descriptor masses over internal-label orbits gives the automorphism correction.

- [Manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Source audit](SOURCE_AUDIT.md) and [credits](docs/CREDITS.md)
- [Proposal implementation](checks/tail1.py) and [executable checks](checks/verify.py)
- [Lean proofs](lean/TailOneProposals/Main.lean) and [Palomar metadata](lean/palomar/TailOneProposals/formalization.yaml)
- [Standalone archive](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

## Verification

```sh
python3 checks/verify.py
(cd lean && lake build && lake env lean scripts/Audit.lean)
(cd submission && sha256sum -c SHA256SUMS)
```

The executable checks compare proposal codes with the distance definition, verify the inverse and transition masses, reconstruct the candidate descriptors from arc differences, and check a quotient balance example.

The Lean scope includes the distance and incidence criterion, existence and uniqueness of slots, valid reversal, the changed-arc search, the three-leaf multiplicity witness, and the quotient balance and proposal ratio given orbit sizes. The manuscript proves the general multiplicity upper bound, gives the reticulation witness and supplies the orbit-stabilizer interpretation.
