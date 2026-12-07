# Verification

Run `python checks/verify.py` from the package root and compare the output with [results.json](checks/results.json). The checker enumerates coarse faces and binary endpoint trees, matches the child-block projections to clade compatibility, and tests the product mean against independently evaluated losses. Exact rational posterior sums verify the product minimax formula. Finite walk enumeration and the gambler's-ruin tail verify the last-passage formula.

The reference program accepts rooted clade maps and computes the local factor projection, streaming topology signs on a known binary or ternary scaffold, a folded-walk error bound, and the rational product experiment. Streaming sums use exact rational arithmetic on the supplied lengths. The manuscript gives a directional net bound for arbitrary polytomies.

Lean verifies child-block unions, finite fold signs, conditional chart implications, the event union bound, factorization of the likelihood optimizer, the finite affinity inequality, the binomial affinity and reflection calculations, and the mixed-direction inequality. The manuscript proves the BHV normal-log factor, stochastic localization, concentration, and minimax comparison. Run `lake build` and `lake env lean scripts/Audit.lean` from `lean`.

Run `python checks/build_archive.py` to reproduce the standalone archive and checksum.
