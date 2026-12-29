module
public meta import Lean.Elab.Command
import all Parsimony.Corners
import all Parsimony.Defs
import all Parsimony.Equal
import all Parsimony.Law
import all Parsimony.Main
import all Parsimony.Message
import all Parsimony.Perfect
import all Parsimony.Rows
import all Parsimony.Score
import all Parsimony.Sharp
import all Parsimony.Short
import all Parsimony.Tail
import all Parsimony.Threshold
import all Parsimony.Triangle
import all Parsimony.Vertices
import all Parsimony.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`Parsimony.Corners, `Parsimony.Defs, `Parsimony.Equal, `Parsimony.Law, `Parsimony.Main, `Parsimony.Message, `Parsimony.Perfect, `Parsimony.Rows, `Parsimony.Score, `Parsimony.Sharp, `Parsimony.Short, `Parsimony.Tail, `Parsimony.Threshold, `Parsimony.Triangle, `Parsimony.Vertices, `Parsimony.Solution]
  let required : List Name := [`ParsimonyChallenge.localFormula, `ParsimonyChallenge.shortEdges, `ParsimonyChallenge.rowGap, `ParsimonyChallenge.lengthTenth, `ParsimonyChallenge.sharp, `ParsimonyChallenge.threshold]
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
