module

public meta import Lean.Elab.Command
import all LikelihoodMST.Allocation
import all LikelihoodMST.Defs
import all LikelihoodMST.Fitting
import all LikelihoodMST.Geometry
import all LikelihoodMST.Grid
import all LikelihoodMST.Main
import all LikelihoodMST.Mixture
import all LikelihoodMST.Pair
import all LikelihoodMST.Path
import all LikelihoodMST.Solution
import all LikelihoodMST.Spanning
import all LikelihoodMST.Steiner
import all LikelihoodMST.Tour

/-! Inspect every local declaration, including auxiliary and private declarations. -/

open Lean Elab Command

namespace Audit

meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

meta def isLibraryModule (m : Name) : Bool :=
  (`LikelihoodMST).isPrefixOf m

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        let axs ← liftCoreM <| collectAxioms c
        if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  unless bad.isEmpty do
    throwError m!"nonstandard axioms used by {bad}"
  logInfo "Library and solution use only the standard axioms."

end Audit

#audit

#print axioms LikelihoodMSTChallenge.log_mixture
#print axioms LikelihoodMSTChallenge.column_allocation
#print axioms LikelihoodMSTChallenge.allocate
#print axioms LikelihoodMSTChallenge.counted_allocation
#print axioms LikelihoodMSTChallenge.mesh_entry
#print axioms LikelihoodMSTChallenge.rounded_column
#print axioms LikelihoodMSTChallenge.graph_transfer
#print axioms LikelihoodMSTChallenge.decode_parts
#print axioms LikelihoodMSTChallenge.budget_feasible
#print axioms LikelihoodMSTChallenge.marginal_transfer
#print axioms LikelihoodMSTChallenge.symmetric_spanning
#print axioms LikelihoodMSTChallenge.clipped_minimum
#print axioms LikelihoodMSTChallenge.key_order
#print axioms LikelihoodMSTChallenge.singleton_limit
#print axioms LikelihoodMSTChallenge.tour_bound
#print axioms LikelihoodMSTChallenge.broken_tour
#print axioms LikelihoodMSTChallenge.spanning_bound
#print axioms LikelihoodMSTChallenge.tour_exists
#print axioms LikelihoodMSTChallenge.symmetric_pair
#print axioms LikelihoodMSTChallenge.fill_deficits
#print axioms LikelihoodMSTChallenge.fit_component
