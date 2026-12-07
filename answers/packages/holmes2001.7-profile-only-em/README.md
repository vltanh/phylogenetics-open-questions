# Learning only equilibrium profiles in unaligned TKF91 models

This manuscript treats frequency-only EM for raw leaf words at fixed indel parameters and redraw clocks. It sums equilibrium draws with observable descendants. The one-site model gives a profile recovery bound from known distinct geometric spacer ratios.

- [Manuscript PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact arithmetic checks](checks/verify.py) and [independent likelihood and marginal checks](checks/review.py)
- [Lean proofs](lean/ProfileOnlyEM/Main.lean) and [proof correspondence](docs/CREDITS.md)
- [Standalone Lean source](submission/holmes2001.7-palomar.zip) and [checksum](submission/archive.sha256)

Run `python checks/verify.py` and `python checks/review.py` from the package directory. The registered Lean proofs cover residue-tree pruning, the visible-count derivative for a finite polynomial, the penalized EM step and invertible one-site linear recovery. The countable-history aggregation, construction and complexity of the TKF91 transducer, raw-word summary law and finite-sample bound are manuscript proofs.
