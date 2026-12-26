module
public meta import Lean.Elab.Command
import all ProjectedWavefront.AlnBasic
import all ProjectedWavefront.Band
import all ProjectedWavefront.BandCount
import all ProjectedWavefront.ClipCredit
import all ProjectedWavefront.Clipping
import all ProjectedWavefront.Defs
import all ProjectedWavefront.Geometry
import all ProjectedWavefront.PairBounds
import all ProjectedWavefront.QueueSound
import all ProjectedWavefront.Results
import all ProjectedWavefront.Runs
import all ProjectedWavefront.SearchComplete
import all ProjectedWavefront.Transitions
import all ProjectedWavefront.Solution

open Lean Elab Command
namespace Audit
meta def results : List (String × Name) :=
  [("clip", ``ProjectedWavefront.gaps_necessary),
   ("clip", ``ProjectedWavefront.column_credit),
   ("clip", ``ProjectedWavefront.first_clip),
   ("clip", ``ProjectedWavefront.last_clip),
   ("clip", ``ProjectedWavefront.multi_clip),
   ("dom", ``ProjectedWavefront.dominance),
   ("dom", ``ProjectedWavefront.common_cancel),
   ("dom", ``ProjectedWavefront.run_in_region),
   ("dom", ``ProjectedWavefront.allowed_prefix),
   ("search", ``ProjectedWavefront.farthest_unique),
   ("search", ``ProjectedWavefront.search_value),
   ("bound", ``ProjectedWavefront.proper_separations),
   ("bound", ``ProjectedWavefront.band),
   ("bound", ``ProjectedWavefront.key_count)]
meta def bridges : List (String × Name) :=
  [("clip", ``ProjectedWavefront.pair_clip_credit),
   ("clip", ``ProjectedWavefront.cost_clipped),
   ("dom", ``ProjectedWavefront.cancel_common),
   ("dom", ``ProjectedWavefront.free_region),
   ("dom", ``ProjectedWavefront.clipped_suffix)]
meta def standard : List Name := [``propext, ``Classical.choice, ``Quot.sound]
meta def used (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some ci => ci.type.getUsedConstants
  | none => #[]
run_cmd do
  let env ← getEnv
  let mut library : NameSet := {}
  for (m,d) in env.header.moduleNames.zip env.header.moduleData do
    if (`ProjectedWavefront).isPrefixOf m && m != `ProjectedWavefront.Challenge then
      for n in d.constNames do library := library.insert n
  let mut bad : Array Name := #[]
  for n in library do
    let axioms ← liftCoreM <| collectAxioms n
    if axioms.any (fun a => !standard.contains a) then bad := bad.push n
  for (_,n) in results do
    let axioms ← liftCoreM <| collectAxioms n
    logInfo m!"{n}: {axioms}"
  unless bad.isEmpty do throwError m!"Nonstandard axioms: {bad}"
  logInfo m!"Audited {library.size} library declarations including private/generated helpers; only standard axioms."
  let roots := results.map (·.2)
  let mut rows : Array String := #[]
  for (label,n) in results do
    let mut visited : NameSet := {}
    let mut stack := (used env n).toList
    let mut found : Array Name := #[]
    while true do
      match stack with
      | [] => break
      | x :: rest =>
        stack := rest
        if x == n || visited.contains x then continue
        visited := visited.insert x
        if roots.contains x then
          found := found.push x
          continue
        if (bridges.map (·.2)).contains x then found := found.push x
        if library.contains x then stack := (used env x).toList ++ stack
    rows := rows.push (s!"{label}\t{n}\t{label}" ++
      if found.isEmpty then "" else "\t" ++ String.intercalate "," (found.toList.map toString))
  IO.FS.createDirAll "../checks/runtime"
  IO.FS.writeFile "../checks/runtime/route-deps.tsv" (String.intercalate "\n" rows.toList ++ "\n")
  logInfo m!"Recorded routes for {results.length} original targets."
end Audit
