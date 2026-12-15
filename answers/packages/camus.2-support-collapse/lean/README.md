# CAMUS quartet filtering

Lean proves the filter tests for every tie order, the population thresholds, retention odds, the finite-sample bounds under an explicit product law, calibration and the matched channel transitions including the score comparison. It checks the maximum over a given path and the rational coalescent mixture. The graph interpretation, the derivation of the mixture from the coalescent, numerical probability table and external CAMUS execution are outside Lean.

Run `lake build` and `lake env lean scripts/Audit.lean`. The [proof map](../README.md) relates the library to the manuscript. [Challenge](palomar/CamusCollapse/Challenge.lean) lists comparison targets. [Solution](palomar/CamusCollapse/Solution.lean) imports the implementation independently.
