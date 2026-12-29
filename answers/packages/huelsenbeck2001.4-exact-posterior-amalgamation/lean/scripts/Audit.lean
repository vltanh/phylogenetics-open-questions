import Lean.Elab.Command
import PosteriorAmalgamation.Main
import PosteriorAmalgamation.Solution

#print axioms PosteriorAmalgamation.Tree.prune_count
#print axioms PosteriorAmalgamation.Tree.Same.count_eq
#print axioms PosteriorAmalgamation.decompose_same
#print axioms PosteriorAmalgamation.decompose_core
#print axioms PosteriorAmalgamation.Decor.sunflower_gluing
#print axioms PosteriorAmalgamation.coupling_total
#print axioms PosteriorAmalgamation.sampler_tree_marginal
#print axioms PosteriorAmalgamation.entropy_eq_KL
#print axioms PosteriorAmalgamation.barycenter_probability
#print axioms PosteriorAmalgamation.loss_decomposition
#print axioms PosteriorAmalgamation.loss_lower_bound
#print axioms PosteriorAmalgamation.loss_attained
#print axioms PosteriorAmalgamation.loss_eq_iff
#print axioms PosteriorAmalgamation.js_zero_iff

open Lean Elab Command

elab "#auditPosteriorAmalgamation" : command => do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (moduleName, data) in env.header.moduleNames.zip env.header.moduleData do
    if (`PosteriorAmalgamation).isPrefixOf moduleName && moduleName != `PosteriorAmalgamation.Challenge then
      for declaration in data.constNames do
        count := count + 1
        let dependencies ← liftCoreM <| collectAxioms declaration
        unless dependencies.all (allowed.contains ·) do
          throwError m!"Unexpected dependencies in {declaration}: {dependencies}"
  logInfo m!"Audited {count} declarations; only the permitted standard dependencies occur."

#auditPosteriorAmalgamation
