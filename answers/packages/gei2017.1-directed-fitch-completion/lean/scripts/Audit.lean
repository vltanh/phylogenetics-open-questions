import Lean.Elab.Command
import FitchCompletion
import FitchCompletion.Solution

open Lean Elab Command

elab "#audit_fitch" : command => do
  let env ← getEnv
  let allowed : List Name := [`propext, `Quot.sound, `Classical.choice]
  let mut library : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if (`FitchCompletion).isPrefixOf m && m != `FitchCompletion.Challenge then
      for c in d.constNames do
        library := library.insert c
  let mut bad : Array Name := #[]
  for c in library do
    let axioms ← liftCoreM <| collectAxioms c
    if axioms.any (!allowed.contains ·) then bad := bad.push c
  for n in [``FitchCompletion.anchor_rank, ``FitchCompletion.constructed_preserves,
      ``FitchCompletion.constructed_cost_bound, ``FitchCompletion.completion_extract,
      ``FitchCompletion.reduction_iff, ``FitchCompletion.quadratic_reduction,
      ``FitchCompletion.amplify_tournament, ``FitchCompletion.vertex_certificate,
      ``FitchCompletion.approximation_ratio] do
    let axioms ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axioms}"
  unless bad.isEmpty do
    throwError m!"Nonstandard axioms used by: {bad}"
  logInfo m!"PASS: all {library.size} library/Solution declarations use only standard axioms."

#audit_fitch
