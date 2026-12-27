# Package and review scope

The source archive contains this note, TeX and PDF, the Python implementation and verifier, and the Lean and Palomar sources. The pinned toolchain is Lean `v4.37.0-rc1` with Mathlib at `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`. The Lake manifest pins the other Lean dependencies. Python uses its standard library.

Regenerate the archive with `python checks/package.py` and verify it with `python checks/package.py --check`.

Ten identical theorem targets in Challenge and Solution remain unfinished. They cover expected score additivity, normalized path rewards, candidate feasibility and state counts, stage-wise expected gain, the secondary-structure likelihood, the reward interval certificate and its additive form, and the denominator reversal. The count-indexed Lean statement specifies recurrences and their correspondence to path sums. The manuscript proves the recurrence and gives runtime and storage analysis. Lean elaboration, kernel verification, and Comparator compilation are deferred.

The Python checks compare 40 optimizer and interval cases with exhaustive independent path-and-mark enumeration. They also check the denominator reversal, positive model-based gain from repositioning one free residue, and three SPS/complete-column disagreements. The checks use synthetic data.
