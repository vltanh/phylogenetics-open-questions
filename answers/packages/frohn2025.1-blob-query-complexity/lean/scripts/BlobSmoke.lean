module

public import BlobQueries.InferenceDefs

@[expose] public section

namespace BlobQueries.Smoke

open Consensus

def lookup (n : Nat) (answers : Array Char) (q : QuartetRequest Nat) : Answer :=
  match answers[((q.a * n + q.b) * n + q.c) * n + q.d]? with
  | some '1' => .first
  | some '2' => .second
  | some '3' => .third
  | _ => .unresolved

def mask (side : Finset Nat) : Nat :=
  side.sum (fun i => 2 ^ i)

/-- Read the complete ordered quartet table and independent target split masks. -/
def check (line : String) : IO Unit := do
  let nStr :: table :: expected := line.splitOn " "
    | throw (IO.userError "Malformed quartet fixture")
  let n := nStr.toNat!
  unless n ≥ 2 && table.length = n ^ 4 do
    throw (IO.userError "Invalid table size")
  let xs := (List.range (n - 2)).map (· + 2)
  let O := lookup n table.toList.toArray
  let pg := reconstruct 0 1 xs
  let ideal := evalOracle O pg
  let calls ← IO.mkRef ([] : List (QuartetRequest Nat))
  let run ← runOracleIO (fun q => do
    unless [q.a,q.b,q.c,q.d].Nodup && [q.a,q.b,q.c,q.d].all (· < n) do
      throw (IO.userError "Invalid quartet")
    calls.modify (q :: ·)
    pure (O q)) (estimate 0 1 xs)
  unless (← calls.get).reverse = ideal.queries && run.queries = ideal.queries &&
      run.queries.length ≤ budget n && run.value = some ideal.value do
    throw (IO.userError "The guarded run disagrees with the exact trace")
  unless ideal.value.image mask = (expected.map String.toNat!).toFinset do
    throw (IO.userError "Unexpected oriented splits")

def negativeTests : IO Unit := do
  let invalid : OracleProgram (QuartetRequest Nat) Nat :=
    .ask ⟨0,1,2,2⟩ fun _ => .done 0
  let denied ← runOracleIO (fun _ => throw (IO.userError "Repeated label reached oracle"))
    (guarded 1 invalid)
  unless denied.value = none && denied.queries.isEmpty do
    throw (IO.userError "Invalid request accepted")
  let exhausted ← runOracleIO (fun _ => throw (IO.userError "Query beyond budget"))
    (guarded 0 (reconstruct 0 1 [2,3]))
  unless exhausted.value = none && exhausted.queries.isEmpty do
    throw (IO.userError "Zero budget ignored")

def batch : IO Unit := do
  negativeTests
  let stdin ← IO.getStdin
  let mut seen := false
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    check line.trimAscii.toString
    seen := true
  unless seen do throw (IO.userError "Expected quartet fixtures on stdin")
  IO.println "PASS guarded and pure reconstruction with exact oriented split masks"

end BlobQueries.Smoke

def main : IO Unit := BlobQueries.Smoke.batch
