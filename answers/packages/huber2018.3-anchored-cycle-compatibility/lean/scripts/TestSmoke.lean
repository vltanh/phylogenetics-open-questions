module

public import AnchoredCycle.ForcedDefs
public import AnchoredCycle.OptDefs
import all Mathlib.Data.List.Sublists
import all Mathlib.Data.List.Defs
import all Mathlib.Data.Nat.Factorial.Basic
import all Mathlib.Data.Nat.Choose.Basic
import all Mathlib.Data.Multiset.Defs
import all Mathlib.Data.Multiset.MapFold
import all Mathlib.Data.Multiset.Basic
import all Mathlib.Data.Multiset.Dedup
import all Mathlib.Data.Multiset.AddSub
import all Mathlib.Data.Multiset.UnionInter
import all Mathlib.Data.Multiset.Filter
import all Mathlib.Data.Finset.Defs
import all Mathlib.Data.Finset.Basic
import all Mathlib.Data.Finset.Union
import all Mathlib.Data.Finset.Insert
import all Mathlib.Data.Finset.Image
import all Mathlib.Data.Finset.Card
import all Mathlib.Data.Multiset.Bind
import all Mathlib.Data.Multiset.Powerset
import all Mathlib.Data.Finset.Powerset
import all AnchoredCycle.Defs
import all AnchoredCycle.OptDefs
import all AnchoredCycle.SearchDefs
import all AnchoredCycle.WindowDefs
import all AnchoredCycle.ForcedDefs
import all Mathlib.Data.Finset.Sort
import all Mathlib.Data.Multiset.Sort
import all Mathlib.Data.List.Sort
import all Mathlib.Data.Fintype.Defs
import all Mathlib.Data.Fintype.Basic
import all Mathlib.Data.Fintype.Fin
import all Mathlib.Algebra.BigOperators.Group.Finset.Basic
import all Mathlib.Order.Fin.Basic
import all Mathlib.Algebra.Ring.Rat
import all Mathlib.Algebra.Field.Rat
import all Mathlib.Algebra.BigOperators.Group.Finset.Defs
import all Mathlib.Algebra.BigOperators.Group.Multiset.Defs
import all Mathlib.Algebra.BigOperators.Group.List.Defs
import all Mathlib.Data.Multiset.FinsetOps

@[expose] public section

open AnchoredCycle

def parse (s : String) : IO Nat := do
  let some v := s.toNat? | throw (IO.userError "Expected a natural number")
  return v

abbrev Panel := Finset (Fin 5)
abbrev Row := Qnet (Fin 5)

def table (s : String) : IO (Finset Row) := do
  -- Fixtures list four-sets in lexicographic order.
  let ps := (Window.panels (Finset.univ : Panel)).reverse
  let codes := s.splitOn ","
  unless ps.length == codes.length do throw (IO.userError "Table length")
  let mut chosen := ∅
  for (p,code) in ps.zip codes do
    if code != "_" then
      let i ← parse code
      let some q := (Window.options p)[i]? | throw (IO.userError "Quarnet code")
      chosen := insert q chosen
  return chosen

def checkClosure (observed expected : String) (joined : Bool) : IO Unit := do
  let full : Panel := Finset.univ
  let t : Search.Plan Panel := if joined then .join (.leaf full) (.leaf full) else .leaf full
  let F ← table observed
  let actual := Window.inferAll full t F
  if expected == "no" then
    unless actual.isNone do throw (IO.userError "Inconsistent data accepted")
  else
    let forced ← table expected
    unless actual == some forced do
      throw (IO.userError s!"Closure mismatch on {observed}")

def checkDP (n rows score : String) : IO Unit := do
  let order := List.range (← parse n)
  let mut pairs : List (Triple Nat × ℚ) := []
  for row in rows.splitOn "," do
    if row != "_" then
      let [a,b,c,w] ← (row.splitOn " ").mapM parse | throw (IO.userError "Triple and weight")
      pairs := (⟨a,b,c⟩,w) :: pairs
  let constraints := (pairs.map Prod.fst).toFinset
  let weights := fun t => (pairs.lookup t).getD 0
  let answer := Opt.solve constraints weights order order.length order.toFinset
  let expected ← parse score
  unless answer.2 == expected && answer.1.toFinset == order.toFinset &&
      answer.1.length == order.length do throw (IO.userError "Optimum or order mismatch")
  let direct := constraints.sum fun t => if Between answer.1 t then weights t else 0
  unless direct == expected do throw (IO.userError "Witness score mismatch")

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut seen := false
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    seen := true
    match line.trimAscii.toString.splitOn "|" with
    | ["dp",n,rows,score] => checkDP n rows score
    | ["closure",src,dst] => checkClosure src dst false
    | ["join",src,dst] => checkClosure src dst true
    | ["legal",codes,bit] =>
      let F ← table codes
      unless decide (Window.Legal F) == (bit == "1") do
        throw (IO.userError s!"Literal rules mismatch on {codes}")
    | _ => throw (IO.userError "Unexpected fixture")
  unless seen do throw (IO.userError "Empty fixture stream")
  IO.println "PASS Lean window legality, join, forced closure and weighted witnesses"
