# Two-output degrees and quotient lifts for group multiplication ideals

This draft addresses `sturmfels2005.2`, the question after Conjecture 29 on p. 220 of Sturmfels and Sullivant. It characterizes the two-output generator degrees and the central quotients that lift every pair in a margin fiber. For arbitrary quotients it proves a row-copy lifting result and transfers degree bounds on the nonnegative real solution locus. It gives an explicit degree-eight fiber for the symmetric group. The full invariant remains undetermined for general groups, including uniform finiteness in the nonabelian case.

- [Paper source](docs/paper.tex) and [PDF](docs/paper.pdf).
- Run `python checks/verify.py` to reproduce the complete two-table fiber and accepted-prefix counts. Run `python checks/check_statements.py` to compare the draft statements and independent Challenge definitions.
- The [theorem map](docs/theorem-map.tsv) gives nine Lean targets. The two-output target states the exact degree characterization. The count of indispensable generators and the Davenport comparison are in the paper. The Lean targets use fiber connectivity directly. The equivalence to homogeneous ideal generation, the split-quotient corollary, and the concrete dihedral obstruction are in the paper. The `S3` target states the fiber and disjointness needed for the degree obstruction.
- [Standalone source](palomar-source.zip) includes the pinned Lean project, Palomar Challenge and Solution, Comparator configuration, and file hashes. The nine library proofs are unfinished. The nine Challenge holes are intentional. Lean and Comparator compilation are deferred.

Bernd Sturmfels and Seth Sullivant posed the question. The-Anh Vu-Le directed the work. OpenAI Codex developed the proof, checks, manuscript, and Lean draft. A separate Codex agent independently reviewed the arguments and reproduced the symmetric-group fiber.
