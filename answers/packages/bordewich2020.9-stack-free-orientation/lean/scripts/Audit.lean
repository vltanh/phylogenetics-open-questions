module
public meta import Lean.Elab.Command
import all StackOrientation.Basic
import all StackOrientation.Blend
import all StackOrientation.Build
import all StackOrientation.Count
import all StackOrientation.Cut
import all StackOrientation.Defs
import all StackOrientation.Design
import all StackOrientation.Gates
import all StackOrientation.Join
import all StackOrientation.Layout
import all StackOrientation.Level
import all StackOrientation.Path
import all StackOrientation.Ports
import all StackOrientation.Rank
import all StackOrientation.Results
import all StackOrientation.Sat
import all StackOrientation.Sharp
import all StackOrientation.Space
import all StackOrientation.Strip
import all StackOrientation.Table
import all StackOrientation.Template
import all StackOrientation.Wiring
import all StackOrientation.Solution

open Lean Elab Command

elab "#verify_pr" : command => do
  let env ← getEnv
  let included : List Name := [`StackOrientation.Basic, `StackOrientation.Blend, `StackOrientation.Build, `StackOrientation.Count, `StackOrientation.Cut, `StackOrientation.Defs, `StackOrientation.Design, `StackOrientation.Gates, `StackOrientation.Join, `StackOrientation.Layout, `StackOrientation.Level, `StackOrientation.Path, `StackOrientation.Ports, `StackOrientation.Rank, `StackOrientation.Results, `StackOrientation.Sat, `StackOrientation.Sharp, `StackOrientation.Space, `StackOrientation.Strip, `StackOrientation.Table, `StackOrientation.Template, `StackOrientation.Wiring, `StackOrientation.Solution]
  let required : List Name := [`StackOrientationChallenge.prefix_bound, `StackOrientationChallenge.path_bound, `StackOrientationChallenge.input_width, `StackOrientationChallenge.sharp_cut, `StackOrientationChallenge.strip_level, `StackOrientationChallenge.compatible_cost_iff, `StackOrientationChallenge.table_exact, `StackOrientationChallenge.state_bound, `StackOrientationChallenge.all_root_tables, `StackOrientationChallenge.viable, `StackOrientationChallenge.bridge_in, `StackOrientationChallenge.sat_iff, `StackOrientationChallenge.wiring_valid, `StackOrientationChallenge.bridge_iff, `StackOrientationChallenge.arbitrary_iff]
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
