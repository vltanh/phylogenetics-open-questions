module
public meta import Lean.Elab.Command
import all RandomCFN.Brackets
import all RandomCFN.Defs
import all RandomCFN.Envelope
import all RandomCFN.Frequency
import all RandomCFN.Minimum
import all RandomCFN.Phase
import all RandomCFN.Window
import all RandomCFN.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`RandomCFN.Brackets, `RandomCFN.Defs, `RandomCFN.Envelope, `RandomCFN.Frequency, `RandomCFN.Minimum, `RandomCFN.Phase, `RandomCFN.Window, `RandomCFN.Solution]
  let required : List Name := [`RandomCFNChallenge.lower, `RandomCFNChallenge.projected, `RandomCFNChallenge.swap, `RandomCFNChallenge.sideMin, `RandomCFNChallenge.within, `RandomCFNChallenge.minimum, `RandomCFNChallenge.root, `RandomCFNChallenge.attain, `RandomCFNChallenge.best, `RandomCFNChallenge.wrong, `RandomCFNChallenge.third, `RandomCFNChallenge.threshold, `RandomCFNChallenge.frequency, `RandomCFNChallenge.zero, `RandomCFNChallenge.eliminate, `RandomCFNChallenge.nonzero, `RandomCFNChallenge.invariant, `RandomCFNChallenge.interval, `RandomCFNChallenge.certificate, `RandomCFNChallenge.mass, `RandomCFNChallenge.bracket, `RandomCFNChallenge.winning, `RandomCFNChallenge.losing]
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
