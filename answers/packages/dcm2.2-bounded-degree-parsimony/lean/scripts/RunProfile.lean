module

public import OPR.Condition
public meta import OPR.ConditionDefs
public meta import OPR.ApproxDefs
public meta import OPR.CutDefs
public meta import OPR.Defs
public import Lean.Data.Json
public meta import Lean.Data.Json

@[expose] public section

open OPR Lean

structure Query where
  n : Nat
  bits : Array (Array Bool)
  fixed : List Nat
  q : Nat
  edges : List (Nat × Nat × Bool)
  deriving FromJson

def pos (n : Nat) : Taxon Nat → Nat
  | .left => 0
  | .right => 4*n + 1
  | .cherry v side copy => 4*v + 1 + 2*side.toNat + copy.toNat

def modeCode : Mode → Nat
  | .positive => 0
  | .negative => 1
  | .neutral => 2

def evaluate (input : Query) : Json :=
  let vs := List.range input.n
  let es : List (Edge Nat) := input.edges.map (fun (v,w,b) => ⟨v,w,b⟩)
  let sites : List (BinaryCharacter Nat) :=
    input.bits.toList.map (fun b x => b[pos input.n x]!)
  let r := sites.foldl (fun z χ => max z (siteDistance vs χ)) 0
  let report := fun ρ => Json.arr #[toJson (vs.map (fun v => modeCode (ρ v))),
    toJson (binaryProfileScore sites (tree vs ρ))]
  Json.arr #[report (optimizeCover vs input.fixed sites), report (approximate vs sites r input.q),
    toJson (outputMatrix vs (cutClauses es)), toJson (profileBase vs (cutClauses es)),
    toJson ((skeleton vs).leaves.map (errors es)), toJson (totalDistance vs sites)]

def main : IO Unit := do
  let input ← (← IO.getStdin).readToEnd
  let queries : Array Query ← IO.ofExcept ((Json.parse input).bind fromJson?)
  IO.println (toJson (queries.map evaluate)).compress
