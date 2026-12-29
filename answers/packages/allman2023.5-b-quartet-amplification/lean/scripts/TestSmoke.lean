module

public import BlobAmplification.RootDefs
public import BlobAmplification.MatrixDefs
public import BlobAmplification.TraceDefs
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
import all BlobAmplification.Defs
import all BlobAmplification.ScanDefs
import all BlobAmplification.RootDefs
import all BlobAmplification.MatrixDefs
import all BlobAmplification.TraceDefs

@[expose] public section

open BlobAmplification

abbrev Row := Finset ℕ
abbrev Family := Finset Row

def readRow (s : String) : Row :=
  ((s.splitOn ",").map String.toNat!).toFinset

def rowList (s : String) : List Row :=
  if s == "_" then [] else (s.splitOn " ").map readRow

def readSplit (s : String) : IO (Row × Family) := do
  let [a,b,c,d] := (s.splitOn ",").map String.toNat!
    | throw (IO.userError "Malformed split")
  return ({a,b,c,d}, {{a,b},{c,d}})

def checkTrace (T : Table ℕ) (blocks : Family) (s : Scan ℕ) : List Row → Bool
  | [] => decide (s.done = s.known)
  | q::l => decide (q ∈ s.known \ s.done) && checkTrace T blocks (advance T blocks s q) l

def check (line : String) : IO Unit := do
  let [n,src,initial,parts,path,pairs,design,cost,reports] := line.splitOn "|"
    | throw (IO.userError "Malformed fixture")
  let n := n.toNat!
  let table ← (src.splitOn " ").mapM readSplit
  let T : Table ℕ := fun q => ((table.find? (fun r => decide (r.1 = q))).map Prod.snd).getD ∅
  let seeds := (rowList initial).toFinset
  let blocks := (rowList parts).toFinset
  let jobs := rowList path
  let target := jobs.toFinset
  unless checkTrace T blocks (start seeds) jobs do
    throw (IO.userError "Illegal queue trace")
  let answer := finish T blocks (start seeds) jobs
  unless answer.known = target ∧ answer.probes = cost.toNat! ∧
      traceCost T blocks (start seeds) jobs = reports.toNat! do
    throw (IO.userError "Queue results disagree")
  let auto := solve T blocks (table.map Prod.fst) seeds
  unless auto.known = target ∧ auto.done = target ∧ auto.probes = answer.probes do
    throw (IO.userError "Scheduled results disagree")
  unless square (Finset.range n) T seeds = (rowList pairs).toFinset do
    throw (IO.userError "Common-neighbor results disagree")
  unless basis T 0 1 2 [] (List.range' 3 (n-3)) = (rowList design).toFinset do
    throw (IO.userError "Seed construction disagrees")

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut seen := false
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    check line.trimAscii.toString
    seen := true
  unless seen do throw (IO.userError "No fixtures")
  IO.println "PASS Lean queue traces, probes, reports, scheduling, product pass and seed construction"
