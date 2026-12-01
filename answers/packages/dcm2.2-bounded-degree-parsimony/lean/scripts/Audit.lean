import Lean.Elab.Command
import Lean.Util.CollectAxioms
import OPR.Defs
import OPR.Semantic
import OPR.Reduction
import OPR.Structural
import OPR.Bounds
import OPR.Budget
import OPR.Sparsity
import OPR.Main
import OPR.Radius
import OPR.Solution

open Lean Elab Command

/-! Audit every declaration introduced by this project, including private
helpers and the Palomar solution. The independent Challenge is intentionally
not imported: its holes specify the problem, not proofs. -/

run_cmd do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let text := name.toString
    if text.startsWith "OPR." || text.startsWith "OPRChallenge." ||
        text.startsWith "_private.OPR." then
      let axioms ← liftCoreM (collectAxioms name)
      unless axioms.all (fun a => allowed.contains a) do
        throwError "Nonstandard axiom dependency: {name}: {axioms}"
      checked := checked + 1
  logInfo m!"Audited {checked} project declarations: standard axioms only."

#print axioms OPR.fitch_isLeast
#print axioms OPR.unrooted_fitch_isLeast
#print axioms OPR.profile_score
#print axioms OPR.all_refinements
#print axioms OPR.sat_to_OPR
#print axioms OPR.satisfiable_iff_OPR
#print axioms OPR.balanced_character
#print axioms OPR.character_distance_formula
#print axioms OPRChallenge.full_reduction

#print axioms OPR.profile_decomposition
#print axioms OPR.radius_three_decision
#print axioms OPRChallenge.unary_decomposition
#print axioms OPRChallenge.radius_three_algorithm
