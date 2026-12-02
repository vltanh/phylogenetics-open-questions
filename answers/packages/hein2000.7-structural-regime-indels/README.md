# A reversible structural category chain with insertions and deletions

This draft answers **hein2000.7**. Its continuous-time state is a variable-length word of residues and hidden categories. Neighboring categories follow a stationary Markov chain conditional on equilibrium length. Indels insert and remove category states, substitutions use class-specific generators, and local category resampling can change a surviving residue's category. The model has a finite local simulation algorithm and an additive truncation bound for raw leaf likelihoods.

- [Draft manuscript](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact rational reference checks](checks/verify.py)
- [Lean model and target statements](lean/StructuralRegimes)
- [Palomar Challenge, Solution and metadata](lean/palomar/StructuralRegimes)
- [Standalone Palomar source bundle](submission/hein2000.7-palomar.zip) and [SHA-256 digest](submission/archive.sha256)
- [Credits and verification](docs/CREDITS.md)

Run the reference checks from this directory with `python checks/verify.py`. The 12 draft Lean targets have explicit unfinished proofs. Lean and Comparator compilation and Palomar registry verification were deferred. The finite likelihood calculation enumerates the words below the cutoff, making it suitable for small cutoffs. Empirical protein rate calibration and full-length alignment performance remain open.
