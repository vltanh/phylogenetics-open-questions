module
public meta import Lean.Elab.Command
import all RMNetwork.Adjacent
import all RMNetwork.Anchor
import all RMNetwork.Arbor
import all RMNetwork.Bridge
import all RMNetwork.Candidates
import all RMNetwork.Cofactor
import all RMNetwork.Consistent
import all RMNetwork.Decoder
import all RMNetwork.Distance
import all RMNetwork.Emission
import all RMNetwork.Eventual
import all RMNetwork.Extend
import all RMNetwork.Frequency
import all RMNetwork.Grid
import all RMNetwork.Hidden
import all RMNetwork.Identify
import all RMNetwork.Keys
import all RMNetwork.LogDet
import all RMNetwork.Maclaurin
import all RMNetwork.Main
import all RMNetwork.Means
import all RMNetwork.Metric
import all RMNetwork.Model
import all RMNetwork.Optimal
import all RMNetwork.Paths
import all RMNetwork.Profile
import all RMNetwork.Prune
import all RMNetwork.Reconstruct
import all RMNetwork.Recovery
import all RMNetwork.Relabel
import all RMNetwork.Restrict
import all RMNetwork.Scale
import all RMNetwork.Shape
import all RMNetwork.Signs
import all RMNetwork.Span
import all RMNetwork.Statistics
import all RMNetwork.Switch
import all RMNetwork.Trim
import all RMNetwork.Window
import all RMNetwork.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`RMNetwork.Adjacent, `RMNetwork.Anchor, `RMNetwork.Arbor, `RMNetwork.Bridge, `RMNetwork.Candidates, `RMNetwork.Cofactor, `RMNetwork.Consistent, `RMNetwork.Decoder, `RMNetwork.Distance, `RMNetwork.Emission, `RMNetwork.Eventual, `RMNetwork.Extend, `RMNetwork.Frequency, `RMNetwork.Grid, `RMNetwork.Hidden, `RMNetwork.Identify, `RMNetwork.Keys, `RMNetwork.LogDet, `RMNetwork.Maclaurin, `RMNetwork.Main, `RMNetwork.Means, `RMNetwork.Metric, `RMNetwork.Model, `RMNetwork.Optimal, `RMNetwork.Paths, `RMNetwork.Profile, `RMNetwork.Prune, `RMNetwork.Reconstruct, `RMNetwork.Recovery, `RMNetwork.Relabel, `RMNetwork.Restrict, `RMNetwork.Scale, `RMNetwork.Shape, `RMNetwork.Signs, `RMNetwork.Span, `RMNetwork.Statistics, `RMNetwork.Switch, `RMNetwork.Trim, `RMNetwork.Window, `RMNetwork.Solution]
  let required : List Name := [`RMNetworkChallenge.retic_limit, `RMNetworkChallenge.finiteCandidates, `RMNetworkChallenge.evaluationBound, `RMNetworkChallenge.detErrorSharp, `RMNetworkChallenge.detError, `RMNetworkChallenge.windowConsistent, `RMNetworkChallenge.gridConsistent, `RMNetworkChallenge.tripleRead, `RMNetworkChallenge.lookupCorrect, `RMNetworkChallenge.finiteGap, `RMNetworkChallenge.strongImproved, `RMNetworkChallenge.strongRecovery, `RMNetworkChallenge.sizeIdentifies, `RMNetworkChallenge.shortIdentifies, `RMNetworkChallenge.blockIdentifies, `RMNetworkChallenge.mass_maclaurin, `RMNetworkChallenge.tableRecovery, `RMNetworkChallenge.means_control, `RMNetworkChallenge.detOptimal, `RMNetworkChallenge.finiteRecovery, `RMNetworkChallenge.improvedRecovery, `RMNetworkChallenge.signConsistent, `RMNetworkChallenge.orderedConsistent]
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
