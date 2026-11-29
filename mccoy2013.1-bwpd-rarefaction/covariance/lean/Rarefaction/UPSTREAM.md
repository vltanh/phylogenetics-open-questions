# Reused expectation proof

`Defs.lean`, `Main.lean`, and `Mean.lean` are unchanged copies from
commit `3c5b01f53ff2685c45985d1d6de82a17f644ee1f` of
[vltanh/phylogenetics-open-questions, PR #7](https://github.com/vltanh/phylogenetics-open-questions/pull/7),
under `mccoy2013.1-bwpd-rarefaction/lean/Rarefaction/`.

They supply the already established finite-population definitions, subset-counting
bijection, and expectation transform. They are retained here so the covariance
extension is a standalone Lean/Palomar project and can merge independently of PR #7.
No new contribution or verification run is claimed for these copied files.
The new work is in `../RarefactionCovariance/`.
