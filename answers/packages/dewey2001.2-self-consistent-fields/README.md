# Self-consistent alignment fields for sequences of unequal length

The model aligns each input sequence against a common observed center.
Each update uses an arbitrary-gap pair partition. The average-log
profile raises a variational bound. The arithmetic profile extends
Dewey’s weight average to residue marginals at center positions. The
manuscript gives weak-interaction conditions for both iterations and
bounds the full projected-pair partition. [Dewey, §6](https://doi.org/10.1089/106652701300312931)

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex).
- [Correspondence and credits](docs/CREDITS.md).
- [Lean proofs](lean/AlignmentFields/Main.lean) for the finite
  expectation bound, the logarithmic field perturbation and row gain,
  and the arithmetic slot perturbation.
- [Exact recursions and partition checks](checks/verify.py) and
  [log-field enumeration](checks/check_log_field.py).
- [Standalone source](submission/dewey2001.2-palomar.zip) and
  [checksum](submission/archive.sha256).

Run `python checks/verify.py` and `python checks/check_log_field.py` from
this directory.
