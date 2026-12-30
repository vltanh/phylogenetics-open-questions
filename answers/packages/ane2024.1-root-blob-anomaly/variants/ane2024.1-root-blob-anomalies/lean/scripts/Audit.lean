module

public meta import Lean.Elab.Command
import all RootBlob.Defs
import all RootBlob.TreeDefs
import all RootBlob.TreeLaws
import all RootBlob.TreePSD
import all RootBlob.QuartetAverage
import all RootBlob.Mixture
import all RootBlob.Sampling
import all RootBlob.GenealogyDefs
import all RootBlob.GenealogyModel
import all RootBlob.CoalescentDefs
import all RootBlob.CoalescentRestriction
import all RootBlob.CoalescentClockDefs
import all RootBlob.CoalescentDynamics
import all RootBlob.ClockMixtureDefs
import all RootBlob.ClockMixture
import all RootBlob.RoutingDefs
import all RootBlob.ParentalRouting
import all RootBlob.Solution

/-! Check every project constant, with proof bodies exposed, against the standard axiom allowlist.
The Challenge is deliberately excluded: it contains the seven designated statement placeholders. -/

open Lean Elab Command

namespace Audit

meta def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def reported : List Name :=
  [``RootBlob.BinaryTree.quartet_laws,
   ``RootBlob.BinaryTree.quartet_psd,
   ``RootBlob.quartet_energy_identity,
   ``RootBlob.paired_sampling_bound,
   ``RootBlob.finite_sampling_identity,
   ``RootBlob.projective_finite_bound,
   ``RootBlob.extendible_pair_bound,
   ``RootBlob.two_population_matching_bound,
   ``RootBlob.genealogy_stem_bound,
   ``RootBlob.genealogy_stem_strict]

elab "#audit" : command => do
  let env ← getEnv
  let mut names : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`RootBlob).isPrefixOf m && m != `RootBlob.Challenge then
      for n in d.constNames do
        names := names.insert n
  let mut bad : Array Name := #[]
  for n in names do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!allowed.contains ·) then
      bad := bad.push n
  for n in reported do
    let axs ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axs}"
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms in project declarations: {bad}"
  logInfo m!"Checked {names.size} project declarations: only propext, Classical.choice and Quot.sound."

end Audit

#audit
