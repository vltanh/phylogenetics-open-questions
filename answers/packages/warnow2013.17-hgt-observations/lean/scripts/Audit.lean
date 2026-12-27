module

public meta import Lean.Elab.Command
import all TransferObservations.Concentration
import all TransferObservations.Gene
import all TransferObservations.Index
import all TransferObservations.Main
import all TransferObservations.Model
import all TransferObservations.Rates
import all TransferObservations.Selection
import all TransferObservations.Support
import all TransferObservations.Solution
/-! Kernel axiom audit. -/
open Lean Elab Command

elab "audit_transfer" : command => do
  let env ← getEnv
  let standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let required : List Name := [`TransferObservationsChallenge.indexExact,
    `TransferObservationsChallenge.indexPerturbation,
    `TransferObservationsChallenge.retainLong,
    `TransferObservationsChallenge.jcClose,
    `TransferObservationsChallenge.firstTransfer,
    `TransferObservationsChallenge.attainable,
    `TransferObservationsChallenge.thresholds,
    `TransferObservationsChallenge.siteNoise,
    `TransferObservationsChallenge.jcNoise,
    `TransferObservationsChallenge.eventWidth,
    `TransferObservationsChallenge.supportGap,
    `TransferObservationsChallenge.selectClose]
  let mut checked : NameSet := {}
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`TransferObservations).isPrefixOf m && m != `TransferObservations.Challenge then
      for name in d.constNames do
        let axioms ← liftCoreM <| collectAxioms name
        checked := checked.insert name
        if axioms.any (!standard.contains ·) then
          bad := bad.push name
          logInfo m!"{name}: {axioms}"
  unless bad.isEmpty do
    throwError m!"Non-standard axioms in {bad}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  logInfo m!"Checked {checked.size} declarations and all Solution targets"

audit_transfer
