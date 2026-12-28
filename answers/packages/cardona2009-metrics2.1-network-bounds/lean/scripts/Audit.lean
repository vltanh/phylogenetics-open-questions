module
public meta import Lean.Elab.Command
import all NetworkNodalBounds
import all NetworkNodalBounds.Allowance
import all NetworkNodalBounds.Ancestors
import all NetworkNodalBounds.Bounds
import all NetworkNodalBounds.Credit
import all NetworkNodalBounds.Decoded
import all NetworkNodalBounds.Encode
import all NetworkNodalBounds.Envelope
import all NetworkNodalBounds.Events
import all NetworkNodalBounds.Formula
import all NetworkNodalBounds.Generating
import all NetworkNodalBounds.Graph
import all NetworkNodalBounds.Lines
import all NetworkNodalBounds.Model
import all NetworkNodalBounds.Paths
import all NetworkNodalBounds.Penalty
import all NetworkNodalBounds.Ports
import all NetworkNodalBounds.Power
import all NetworkNodalBounds.Program
import all NetworkNodalBounds.RailCharges
import all NetworkNodalBounds.RailCommon
import all NetworkNodalBounds.RailCosts
import all NetworkNodalBounds.RailDegrees
import all NetworkNodalBounds.RailDominators
import all NetworkNodalBounds.RailMotion
import all NetworkNodalBounds.RailPairs
import all NetworkNodalBounds.RailReverse
import all NetworkNodalBounds.RailTotals
import all NetworkNodalBounds.RailTravel
import all NetworkNodalBounds.RailValid
import all NetworkNodalBounds.Rails
import all NetworkNodalBounds.Ranks
import all NetworkNodalBounds.Relabel
import all NetworkNodalBounds.Rows
import all NetworkNodalBounds.Solution
import all NetworkNodalBounds.Timetable
import all NetworkNodalBounds.Travel
import all NetworkNodalBounds.Wires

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
  [("thm:events", ``NetworkNodalBoundsChallenge.program_valid),
   ("thm:recover", ``NetworkNodalBoundsChallenge.program_complete),
   ("lem:travel", ``NetworkNodalBoundsChallenge.split_recurrence),
   ("thm:diameter", ``NetworkNodalBoundsChallenge.exact_diameter),
   ("thm:arithmetic", ``NetworkNodalBoundsChallenge.arithmetic_diameter),
   ("lem:depth", ``NetworkNodalBoundsChallenge.depth_envelope),
   ("thm:ordinary", ``NetworkNodalBoundsChallenge.network_upper_bound),
   ("thm:bound", ``NetworkNodalBoundsChallenge.refined_upper),
   ("lem:family", ``NetworkNodalBoundsChallenge.family_network_valid),
   ("lem:splits", ``NetworkNodalBoundsChallenge.family_split_formula),
   ("thm:reverse", ``NetworkNodalBoundsChallenge.reverse_attains),
   ("thm:reverse", ``NetworkNodalBoundsChallenge.fixed_leaf_family_diameter),
   ("cor:witness", ``NetworkNodalBoundsChallenge.binary_witness),
   ("thm:events", ``NetworkNodalBoundsChallenge.Plan.decoded),
   ("lem:wires", ``NetworkNodalBoundsChallenge.wiring),
   ("lem:wires", ``NetworkNodalBoundsChallenge.Wires.older),
   ("lem:wires", ``NetworkNodalBoundsChallenge.Wires.post_inj),
   ("lem:wires", ``NetworkNodalBoundsChallenge.Wires.post_surj),
   ("thm:recover", ``NetworkNodalBoundsChallenge.Wires.realize),
   ("lem:path", ``NetworkNodalBoundsChallenge.Network.split_entry),
   ("lem:travel", ``NetworkNodalBoundsChallenge.Plan.bound),
   ("lem:travel", ``NetworkNodalBoundsChallenge.Plan.split_bound),
   ("lem:travel", ``NetworkNodalBoundsChallenge.Relabel.split),
   ("lem:credit", ``NetworkNodalBoundsChallenge.Plan.credit_path),
   ("lem:credit", ``NetworkNodalBoundsChallenge.Plan.depth_cap),
   ("lem:credit", ``NetworkNodalBoundsChallenge.Plan.higher),
   ("lem:penalty", ``NetworkNodalBoundsChallenge.Plan.deficit),
   ("lem:penalty", ``NetworkNodalBoundsChallenge.Plan.charge),
   ("lem:penalty", ``NetworkNodalBoundsChallenge.selected_penalty),
   ("lem:balance", ``NetworkNodalBoundsChallenge.balance),
   ("lem:family", ``NetworkNodalBoundsChallenge.Family.valid),
   ("lem:paths", ``NetworkNodalBoundsChallenge.Family.path_exact),
   ("lem:paths", ``NetworkNodalBoundsChallenge.Family.path_lower),
   ("lem:parents", ``NetworkNodalBoundsChallenge.Family.dom_right),
   ("lem:parents", ``NetworkNodalBoundsChallenge.Family.dom_A),
   ("lem:column", ``NetworkNodalBoundsChallenge.Family.inside_bound),
   ("lem:motion", ``NetworkNodalBoundsChallenge.Family.motion_eq),
   ("lem:motion", ``NetworkNodalBoundsChallenge.Family.motion_le),
   ("lem:mass", ``NetworkNodalBoundsChallenge.Family.mass_eq),
   ("lem:mass", ``NetworkNodalBoundsChallenge.Family.distance)]

elab "#audit_nodal" : command => do
  let env ← getEnv
  let included : List Name := [`NetworkNodalBounds, `NetworkNodalBounds.Allowance, `NetworkNodalBounds.Ancestors, `NetworkNodalBounds.Bounds, `NetworkNodalBounds.Credit, `NetworkNodalBounds.Decoded, `NetworkNodalBounds.Encode, `NetworkNodalBounds.Envelope, `NetworkNodalBounds.Events, `NetworkNodalBounds.Formula, `NetworkNodalBounds.Generating, `NetworkNodalBounds.Graph, `NetworkNodalBounds.Lines, `NetworkNodalBounds.Model, `NetworkNodalBounds.Paths, `NetworkNodalBounds.Penalty, `NetworkNodalBounds.Ports, `NetworkNodalBounds.Power, `NetworkNodalBounds.Program, `NetworkNodalBounds.RailCharges, `NetworkNodalBounds.RailCommon, `NetworkNodalBounds.RailCosts, `NetworkNodalBounds.RailDegrees, `NetworkNodalBounds.RailDominators, `NetworkNodalBounds.RailMotion, `NetworkNodalBounds.RailPairs, `NetworkNodalBounds.RailReverse, `NetworkNodalBounds.RailTotals, `NetworkNodalBounds.RailTravel, `NetworkNodalBounds.RailValid, `NetworkNodalBounds.Rails, `NetworkNodalBounds.Ranks, `NetworkNodalBounds.Relabel, `NetworkNodalBounds.Rows, `NetworkNodalBounds.Solution, `NetworkNodalBounds.Timetable, `NetworkNodalBounds.Travel, `NetworkNodalBounds.Wires]
  let required : List Name := [`NetworkNodalBoundsChallenge.program_valid, `NetworkNodalBoundsChallenge.program_complete, `NetworkNodalBoundsChallenge.split_recurrence, `NetworkNodalBoundsChallenge.exact_diameter, `NetworkNodalBoundsChallenge.arithmetic_diameter, `NetworkNodalBoundsChallenge.depth_envelope, `NetworkNodalBoundsChallenge.network_upper_bound, `NetworkNodalBoundsChallenge.refined_upper, `NetworkNodalBoundsChallenge.family_network_valid, `NetworkNodalBoundsChallenge.family_split_formula, `NetworkNodalBoundsChallenge.reverse_attains, `NetworkNodalBoundsChallenge.fixed_leaf_family_diameter, `NetworkNodalBoundsChallenge.binary_witness]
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

#audit_nodal
