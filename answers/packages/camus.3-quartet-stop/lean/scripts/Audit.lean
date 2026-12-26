module
public meta import Lean.Elab.Command
import all CamusQuartetStop.Alignment
import all CamusQuartetStop.Cover
import all CamusQuartetStop.Defs
import all CamusQuartetStop.Distance
import all CamusQuartetStop.Feasible
import all CamusQuartetStop.FeasibleDefs
import all CamusQuartetStop.Grafts
import all CamusQuartetStop.Inference
import all CamusQuartetStop.Mixture
import all CamusQuartetStop.Monitoring
import all CamusQuartetStop.MonitoringDefs
import all CamusQuartetStop.Paths
import all CamusQuartetStop.Plateau
import all CamusQuartetStop.Sample
import all CamusQuartetStop.Main
import all CamusQuartetStop.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`CamusQuartetStop.Alignment, `CamusQuartetStop.Cover, `CamusQuartetStop.Defs, `CamusQuartetStop.Distance, `CamusQuartetStop.Feasible, `CamusQuartetStop.FeasibleDefs, `CamusQuartetStop.Grafts, `CamusQuartetStop.Inference, `CamusQuartetStop.Mixture, `CamusQuartetStop.Monitoring, `CamusQuartetStop.MonitoringDefs, `CamusQuartetStop.Paths, `CamusQuartetStop.Plateau, `CamusQuartetStop.Sample, `CamusQuartetStop.Main, `CamusQuartetStop.Solution]
  let required : List Name := [`CamusQuartetStopChallenge.msc_excess, `CamusQuartetStopChallenge.hidden_gall, `CamusQuartetStopChallenge.simultaneous_filter, `CamusQuartetStopChallenge.lower_bound_and_saturation, `CamusQuartetStopChallenge.packing_lower_bound, `CamusQuartetStopChallenge.clade_witness_separation, `CamusQuartetStopChallenge.productiveFacts, `CamusQuartetStopChallenge.productiveTriple, `CamusQuartetStopChallenge.productiveDouble, `CamusQuartetStopChallenge.pathLimit, `CamusQuartetStopChallenge.plateauLimit, `CamusQuartetStopChallenge.caterpillar_plateau, `CamusQuartetStopChallenge.overlap, `CamusQuartetStopChallenge.normalized, `CamusQuartetStopChallenge.productsTV, `CamusQuartetStopChallenge.weightedTV, `CamusQuartetStopChallenge.rare_reticulation, `CamusQuartetStopChallenge.testLimit, `CamusQuartetStopChallenge.localBudget, `CamusQuartetStopChallenge.allSites, `CamusQuartetStopChallenge.graftLaw, `CamusQuartetStopChallenge.radiusLevel, `CamusQuartetStopChallenge.confidence, `CamusQuartetStopChallenge.crossingBound, `CamusQuartetStopChallenge.factorMean, `CamusQuartetStopChallenge.sequentialBudget, `CamusQuartetStopChallenge.coupledBias, `CamusQuartetStopChallenge.completeFilter, `CamusQuartetStopChallenge.prefixFactor, `CamusQuartetStopChallenge.independentTriangle, `CamusQuartetStopChallenge.feasibleCover, `CamusQuartetStopChallenge.feasiblePlateau]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  for name in required do
    unless env.contains name do
      throwError "Solution declaration missing"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for name in required do
    unless checked.contains name do
      throwError "Solution declaration bypassed the library axiom check"
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_pr
