# Learning only equilibrium profiles in unaligned TKF91 models

This draft answers **holmes2001.7** with an exact frequency-only EM step for raw leaf words at fixed indel parameters and redraw clocks. It sums the visible equilibrium draws that can come from ancestral, inserted or refreshed residues. The one-site hidden-class model gives an explicit error bound when the known spacer length ratios are distinct.

- [Paper PDF](docs/paper.pdf) and [TeX](docs/paper.tex)
- [Exact checks](checks/verify.py) and [credits and correspondence](docs/CREDITS.md)
- [Draft Lean targets](lean/ProfileOnlyEM/Main.lean)
- [Standalone Palomar source](submission/holmes2001.7-palomar.zip) and [checksum](submission/archive.sha256)

Run `python checks/verify.py` from this package directory. The six target proofs remain unfinished. Lean and Comparator compilation were deferred.
