# Certified use of full-matrix pairwise arcs in StrAl profile merges

This draft answers the constructive part of **dalli2006.1**. It computes one
optimal structural trace for each pair under PMcomp's probability-matrix
objective and projects its selected arcs into a later StrAl vector-profile
merge. The endpoint relaxation gives a certified score interval using an
ordinary affine grid. An exact larger grid handles merges of bounded live-arc
width. The progressive interface runs the cheap solver first and uses the
exact fallback up to a caller-specified cap.

Run from this directory with Python 3.10 or later.

    python checks/demo.py checks/example.json
    python checks/verify.py

The JSON lists synthetic or anonymous rows with sequences and triples
of zero-based arc endpoints and rational probabilities. The program accepts
supplied matrices and carries out the pairwise and multiple-alignment
calculations. It reports the final alignment and the exact score interval
for each fixed-profile merge. The optional argument --lambda sets the arc
gain and --width controls the exact fallback.

The pairwise procedure optimizes the published PMcomp mathematical
objective in binary-log units. Vector matching follows StrAl Eq. (1),
including its variant with sequence information in paired regions.
The demonstration uses an explicit occupancy-scaled profile-gap scheme.
It does not modify the historical executable. Biological accuracy and
wall-clock comparisons remain open.

- [Draft paper](docs/paper.pdf), [TeX](docs/paper.tex), and [source audit](SOURCE_AUDIT.md)
- [Exact pair scoring](checks/pairwise.py), [hybrid solver](checks/hybrid.py), and [checks](checks/verify.py)
- [Lean definitions](lean/ArcCertified/Defs.lean) and [draft statements](lean/ArcCertified/Main.lean)
- [Standalone Palomar sources](submission/palomar-submission.tar.gz) and [checksum](submission/SHA256SUMS)

Lean 4 is pinned to v4.37.0-rc1 and Mathlib to
31ce06eaadf4a200c0e1407c5f10953cf606b8f8. The six proofs are explicit
placeholders. Lean and Comparator were left uncompiled.

Deniz Dalli, Andreas Wilm, Indra Mainz and Gerhard Steger posed the
question. The-Anh Vu-Le directed the research. OpenAI Codex developed
the algorithm, proof, executable checks, paper and Lean draft.
