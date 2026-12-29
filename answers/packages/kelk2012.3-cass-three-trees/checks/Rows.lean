module

meta import CassThreeTrees.Solution
meta import Lean.Data.Json

open CassThreeTrees Lean

/-- Pair each search profile with the diagram formed by the same choices. -/

meta def wired : Nat → State → List (Profile × Diagram)
  | 0,s => if basePossible s then [(seed s,seedDiagram s)] else []
  | k+1,s => (flexible k s).flatMap fun d =>
    (wired k d.later).flatMap fun sub =>
      let p := expansion s d sub.1
      let g := expandDiagram s d sub.2
      (allowed p d.x (marks s.need)).map fun ij =>
        (attach p d.x ij.1 ij.2, hang g d.x ij.1 ij.2)

/-- Data before testing all slots at an outward step. -/
meta def before (k : Nat) (s : State) (d : Deletion) (p : Profile) (g : Diagram) : Json :=
  let x := d.x
  Json.mkObj [
    ("left",toJson k),("x",toJson x),("active",toJson s.blocks),("need",toJson s.need),
    ("size",toJson g.size),("edges",toJson g.edges),("tags",toJson p.tags),
    ("rows",toJson (p.rows.map (fun r => r.map fun z => (z.path,z.clade)))),
    ("choice",toJson ((List.range g.edges.length).map (profileAt p x))),
    ("allowed",toJson (allowed p x (marks s.need)))]

meta def allNodes : Nat → State → List Json
  | 0,_ => []
  | k+1,s => (flexible k s).flatMap fun d =>
    let sub := wired k d.later
    allNodes k d.later ++ sub.map (fun z =>
      before k s d (expansion s d z.1) (expandDiagram s d z.2))

#eval show IO Unit from do
  for k in [0,1,2,3] do
    unless (wired k initial).isEmpty do throw <| IO.userError "unexpected positive"
    for j in allNodes k initial do
      IO.println j.compress
