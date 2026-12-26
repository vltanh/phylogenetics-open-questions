# Quartet consensus without dominant quartets

For each \(n\ge 5\), a finite profile of complete unrooted binary trees has a unique weighted quartet consensus tree that displays the strictly second-most frequent resolution on every four-set. A full-support profile contains every binary topology. A polynomial-size construction uses at most \(393216n^{17}\) input trees, counting repetitions. The construction realizes arbitrary integral quartet scores up to a positive scaling and per-quartet offsets. [Manuscript](docs/paper.pdf)

Lafond and Scornavacca give the five-leaf case in Theorem 2 of the journal article and ask about every larger leaf count. The project checkpoint gives the overlapping blocks and the signed quartet-isolation construction. [Published result](https://doi.org/10.1016/j.tcs.2018.10.005) · [Project checkpoint](https://github.com/vltanh/phylogenetics-open-questions/pull/48)

Lean verifies the finite block and signed gadget, the Vandermonde nonvanishing condition, and the transfer from realized quartet frequencies to consensus scores and ranks. The manuscript proves the all-order tree construction, affine balancing and profile realizability. [Proof scope](docs/REPORT.md) · [Source archive](palomar-source.zip)

Run `python checks/verify.py` for complete-tree enumeration and exact frequency checks. Run `python checks/affine_balance.py` for affine orbit checks.
