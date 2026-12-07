# Lean scope

Lean proves detailed balance for the finite and end-adjusted event rates, geometric length normalization, and normalization of one embedded jump given its rate law. It proves positivity of the marked bridge proposal, the exact number of single-event length adjustments, and equality of the ancestry-row length with the trajectory endpoint.

For the collapsed update, Lean proves the finite product-of-sums identity for a positive site-factor decomposition and detailed balance of the concrete star kernel given positive collapsed masses. It also proves the interval tests for the acceptance comparison and the factorial-series majorant used by the branch enclosures.

The manuscript supplies normalization of the complete bridge process, the extraction of all local letter factors from the branch ancestry, posterior normalization, the random-scan reachability and holding argument, and the equality of the Appendix A integral with the positive simplex series. The executable checks compare this series with a rational uniformization of the ordered phase chain.

Run `python3 checks/verify.py` and `python3 checks/independent.py` at the package root. In `lean/` run `lake build`, `lake env lean scripts/Audit.lean`, and `lake comparator --config=palomar/TrajectoryMCMC/comparator.json` in a Comparator environment. The solution uses `propext`, `Quot.sound`, and `Classical.choice`.
