module
public meta import Lean.Elab.Command
import all LevelTwoWern.Threshold
import all LevelTwoWern.PoolingDefs
import all LevelTwoWern.Pooling
import all LevelTwoWern.Arms
import all LevelTwoWern.Blobs
import all LevelTwoWern.Bridge
import all LevelTwoWern.Cases
import all LevelTwoWern.Clades
import all LevelTwoWern.Collision
import all LevelTwoWern.Connected
import all LevelTwoWern.Counting
import all LevelTwoWern.Cuts
import all LevelTwoWern.Cycles
import all LevelTwoWern.Defs
import all LevelTwoWern.Degree
import all LevelTwoWern.Distinct
import all LevelTwoWern.Factor
import all LevelTwoWern.FactorDefs
import all LevelTwoWern.Forbidden
import all LevelTwoWern.Frame
import all LevelTwoWern.Gain
import all LevelTwoWern.GraftClades
import all LevelTwoWern.Iso
import all LevelTwoWern.Live
import all LevelTwoWern.Lower
import all LevelTwoWern.Main
import all LevelTwoWern.MakeFrame
import all LevelTwoWern.Matching
import all LevelTwoWern.Moore
import all LevelTwoWern.Normal
import all LevelTwoWern.Normalized
import all LevelTwoWern.Options
import all LevelTwoWern.Parallel
import all LevelTwoWern.Patterns
import all LevelTwoWern.Positive
import all LevelTwoWern.Replace
import all LevelTwoWern.Scaffold
import all LevelTwoWern.Schedule
import all LevelTwoWern.Sharp
import all LevelTwoWern.Signature
import all LevelTwoWern.Six
import all LevelTwoWern.Support
import all LevelTwoWern.SupportDefs
import all LevelTwoWern.Suppression
import all LevelTwoWern.SwitchTree
import all LevelTwoWern.Switches
import all LevelTwoWern.Template
import all LevelTwoWern.Theta
import all LevelTwoWern.Validity
import all LevelTwoWern.WitnessGain
import all LevelTwoWern.Solution

open Lean Elab Command

meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

meta def paperResults : List (String × Name) :=
  [("thm:collision", ``LevelTwoWern.graft_simple),
   ("thm:collision", ``LevelTwoWern.seven_port_collision),
   ("thm:collision", ``LevelTwoWern.grafted_collision),
   ("lem:shape", ``LevelTwoWern.level_two_needs_six),
   ("lem:shape", ``LevelTwoWern.six_leaf_shape),
   ("lem:shape", ``LevelTwoWern.suppression_counterexample),
   ("thm:sharp", ``LevelTwoWern.six_leaf_containment),
   ("thm:sharp", ``LevelTwoWern.six_leaf_quartets_determine_unrooted_graph),
   ("thm:sharp", ``LevelTwoWern.ambiguity_threshold),
   ("thm:states", ``LevelTwoWern.transfer_support),
   ("thm:states", ``LevelTwoWern.six_observations),
   ("thm:states", ``LevelTwoWern.three_states_separate),
   ("thm:states", ``LevelTwoWern.paired_observations),
   ("thm:states", ``LevelTwoWern.two_support),
   ("thm:states", ``LevelTwoWern.small_support),
   ("thm:onegain", ``LevelTwoWern.conditional_one_gain_collision),
   ("thm:absence", ``LevelTwoWern.irreversible_separation),
   ("lem:terminal", ``LevelTwoWern.terminal_pattern),
   ("lem:channel", ``LevelTwoWern.channel_inverse),
   ("lem:positive", ``LevelTwoWern.positive_channel),
   ("thm:pooled", ``LevelTwoWern.pooled_binary)]

elab "#verify_leveltwowern" : command => do
  let env ← getEnv
  let included : List Name := [`LevelTwoWern.Threshold, `LevelTwoWern.PoolingDefs, `LevelTwoWern.Pooling, `LevelTwoWern.Arms, `LevelTwoWern.Blobs, `LevelTwoWern.Bridge, `LevelTwoWern.Cases, `LevelTwoWern.Clades, `LevelTwoWern.Collision, `LevelTwoWern.Connected, `LevelTwoWern.Counting, `LevelTwoWern.Cuts, `LevelTwoWern.Cycles, `LevelTwoWern.Defs, `LevelTwoWern.Degree, `LevelTwoWern.Distinct, `LevelTwoWern.Factor, `LevelTwoWern.FactorDefs, `LevelTwoWern.Forbidden, `LevelTwoWern.Frame, `LevelTwoWern.Gain, `LevelTwoWern.GraftClades, `LevelTwoWern.Iso, `LevelTwoWern.Live, `LevelTwoWern.Lower, `LevelTwoWern.Main, `LevelTwoWern.MakeFrame, `LevelTwoWern.Matching, `LevelTwoWern.Moore, `LevelTwoWern.Normal, `LevelTwoWern.Normalized, `LevelTwoWern.Options, `LevelTwoWern.Parallel, `LevelTwoWern.Patterns, `LevelTwoWern.Positive, `LevelTwoWern.Replace, `LevelTwoWern.Scaffold, `LevelTwoWern.Schedule, `LevelTwoWern.Sharp, `LevelTwoWern.Signature, `LevelTwoWern.Six, `LevelTwoWern.Support, `LevelTwoWern.SupportDefs, `LevelTwoWern.Suppression, `LevelTwoWern.SwitchTree, `LevelTwoWern.Switches, `LevelTwoWern.Template, `LevelTwoWern.Theta, `LevelTwoWern.Validity, `LevelTwoWern.WitnessGain, `LevelTwoWern.Solution]
  let required : List Name := [`LevelTwoWernChallenge.terminal_pattern, `LevelTwoWernChallenge.channel_inverse, `LevelTwoWernChallenge.positive_channel, `LevelTwoWernChallenge.pooled_binary, `LevelTwoWernChallenge.ambiguity_threshold, `LevelTwoWernChallenge.graft_simple, `LevelTwoWernChallenge.seven_port_collision, `LevelTwoWernChallenge.grafted_collision, `LevelTwoWernChallenge.conditional_one_gain_collision, `LevelTwoWernChallenge.irreversible_separation, `LevelTwoWernChallenge.level_two_needs_six, `LevelTwoWernChallenge.six_leaf_shape, `LevelTwoWernChallenge.transfer_support, `LevelTwoWernChallenge.suppression_counterexample, `LevelTwoWernChallenge.six_observations, `LevelTwoWernChallenge.three_states_separate, `LevelTwoWernChallenge.paired_observations, `LevelTwoWernChallenge.six_leaf_containment, `LevelTwoWernChallenge.six_leaf_quartets_determine_unrooted_graph, `LevelTwoWernChallenge.two_support, `LevelTwoWernChallenge.small_support]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : NameSet := {}
  let mut seenModules : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if included.contains m then
      seenModules := seenModules.insert m
      for c in d.constNames do
        unless checked.contains c do
          checked := checked.insert c
          let used ← liftCoreM <| collectAxioms c
          unless used.all allowed.contains do
            throwError m!"{c} uses nonstandard axioms {used}"
  for mod in included do
    unless seenModules.contains mod do
      throwError m!"Missing library or solution module {mod}"
  for name in required do
    unless checked.contains name do
      throwError m!"Missing Solution declaration {name}"
  let targets : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut rows : Array String := #[]
  for (label, n) in paperResults do
    unless checked.contains n do throwError m!"Missing proof declaration {n}"
    let uses := resultUses env checked targets n
    rows := rows.push (s!"{label}\t{n}\t{label}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.writeFile ".lake/route_deps.tsv" ("\n".intercalate rows.toList ++ "\n")
  logInfo m!"Checked {checked.size} declarations including {required.length} Solution targets"

#verify_leveltwowern
