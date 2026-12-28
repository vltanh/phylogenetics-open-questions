# WERN quartet amalgamation

Lean proves the profile classification, completion counts, uniform probabilities and the six-cycle sampling limit, recovery of genetic quartets and paired blocks, QFM pass and score certificates and the selector and QFM success limits given exact-input convergence. The negative limit uses the necessary terminal and split conditions. The manuscript derives those conditions from QFM, interprets the network and bit masks, explains initialization and reconstruction by subdivision, and gives operation bounds. The QTC convergence premise is Theorem 1 of Warnow, Evans and Nakhleh.

Run `lake build` and `lake env lean scripts/Audit.lean`. The [proof map](../README.md) relates the library to the manuscript. [Challenge](palomar/WernQuartets/Challenge.lean) lists comparison targets. [Solution](palomar/WernQuartets/Solution.lean) imports the implementation independently.
