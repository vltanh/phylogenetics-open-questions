# CAMUS support collapse

Lean proves the tie-aware filter criteria, contamination thresholds, retention odds, product-law risk bounds, pair success event and matched channel decisions across cutoffs. For the supplied candidate tables it checks the optimal scores, next lower scores and cluster losses. Tree interpretation, the coalescent derivation, multinomial evaluation, data simulation, software runs and generation of the candidate table are outside Lean.

Run `lake build` and `lake env lean scripts/Audit.lean`. [Challenge](palomar/CamusCollapse/Challenge.lean) lists the comparison targets. [Solution](palomar/CamusCollapse/Solution.lean) imports the implementation independently. [ExperimentData](CamusCollapse/ExperimentData.lean) encodes clades beyond the common constraint by their taxon masks in the order ABCDEFGHO. Bit zero represents A.
