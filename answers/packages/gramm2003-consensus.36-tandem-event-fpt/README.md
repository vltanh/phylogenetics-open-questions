# Event and block-size parameters for tandem duplication parsimony

This package addresses `gramm2003-consensus.36` for the model of Tang, Waterman and Yooseph. One copy is ancestral. Each chronological event copies a contiguous block and places the daughter blocks side by side.

- With site-additive costs, including Hamming, an event budget \(k\) yields an exact \(2^{O(k^2)}\) factor times a polynomial in input size. The search uses the physical order of extant copies and scores each genealogy by fixed-tree parsimony.
- Maximum block size alone is para-NP-hard. The binary Hamming case \(B=1\) uses the split constraints and conditional root-state costs of a Max-Cut reduction.
- A fixed polynomial-time metric on whole words makes the problem NP-hard with three copies and two events.

[Manuscript PDF](docs/paper.pdf) · [TeX](docs/paper.tex) · [Sources](docs/sources.md) · [Lean scope](LEAN.md) · [Standalone source archive](palomar-source.zip)

Run `python checks/verify.py` for the forward and reverse history enumeration, exhaustive site labelings, binary gadget costs and tagged metric examples in [results.json](checks/results.json). Run `python checks/oracle.py` to enumerate complete schedules and compare exhaustive word labels with independent site optimization under directional costs and block charges.
