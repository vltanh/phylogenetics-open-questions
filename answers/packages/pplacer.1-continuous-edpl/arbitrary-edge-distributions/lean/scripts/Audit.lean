import Lean.Elab.Command
import EdgeSpread.Representatives
import EdgeSpread.Solution

open Lean Elab Command

namespace EdgeSpreadAudit

def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def targets : List Name :=
  [``EdgeSpread.chord_bound,
   ``EdgeSpread.mean_mem_interval,
   ``EdgeSpread.gini_nonnegative,
   ``EdgeSpread.gini_upper,
   ``EdgeSpread.endpointLaw_probability,
   ``EdgeSpread.endpointLaw_support,
   ``EdgeSpread.endpoint_exact,
   ``EdgeSpread.dirac_exact,
   ``EdgeSpread.upper_attainment,
   ``EdgeSpread.spread_decomposition,
   ``EdgeSpread.spread_bounds,
   ``EdgeSpread.mean_replacement_attains,
   ``EdgeSpread.endpoint_replacement_attains,
   ``EdgeSpread.spread_mesh_bound,
   ``EdgeSpread.representative_error,
   ``EdgeSpreadChallenge.chord_bound,
   ``EdgeSpreadChallenge.mean_mem_interval,
   ``EdgeSpreadChallenge.gini_nonnegative,
   ``EdgeSpreadChallenge.gini_upper,
   ``EdgeSpreadChallenge.endpointLaw_probability,
   ``EdgeSpreadChallenge.endpointLaw_support,
   ``EdgeSpreadChallenge.endpoint_exact,
   ``EdgeSpreadChallenge.dirac_exact,
   ``EdgeSpreadChallenge.upper_attainment,
   ``EdgeSpreadChallenge.spread_decomposition,
   ``EdgeSpreadChallenge.spread_bounds,
   ``EdgeSpreadChallenge.mean_replacement_attains,
   ``EdgeSpreadChallenge.endpoint_replacement_attains,
   ``EdgeSpreadChallenge.spread_mesh_bound,
   ``EdgeSpreadChallenge.representative_error]

elab "#audit_edge_spread" : command => do
  let env ← getEnv
  let mut checked : NameSet := {}
  for n in targets do
    let axs ← liftCoreM <| collectAxioms n
    unless axs.all (allowed.contains ·) do
      throwError m!"Nonstandard axiom dependency in {n}: {axs}"
    checked := checked.insert n
    logInfo m!"{n}: {axs}"
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`EdgeSpread).isPrefixOf m && m != `EdgeSpread.Challenge then
      for n in d.constNames do
        if checked.contains n then continue
        let axs ← liftCoreM <| collectAxioms n
        unless axs.all (allowed.contains ·) do
          throwError m!"Nonstandard axiom dependency in {n}: {axs}"
        checked := checked.insert n
  logInfo m!"Passed enforced axiom audit for {checked.size} library/Solution declarations."

end EdgeSpreadAudit

#audit_edge_spread
