module

public import AnomalyScore.IntegerDefs
import all AnomalyScore.IntegerDefs
import all AnomalyScore.StartDefs
import all Ectoblob.Defs

@[expose] public section

namespace AnomalyScore.Smoke

def lookup (n : Nat) (entries : Array Nat) : CountTable (Fin n) := fun a b c d =>
  entries[((a.val * n + b.val) * n + c.val) * n + d.val]!

def mask {n : Nat} (side : Finset (Fin n)) : Nat :=
  side.sum fun i => 2 ^ i.val

/-- Each row gives n, r, m, ordered pair counts and the expected oriented split masks. -/
def check (line : String) : IO Unit := do
  let n :: r :: m :: entries :: expected := line.splitOn " "
    | throw (IO.userError "Malformed count fixture")
  let size := n.toNat!
  let vals := ((entries.splitOn ",").map String.toNat!).toArray
  unless size ≥ 4 && vals.size == size ^ 4 && m.toNat! > 0 do
    throw (IO.userError "Invalid table size or locus count")
  if hr : r.toNat! < size then
    let result := countStart ⟨r.toNat!,hr⟩ m.toNat! (lookup size vals)
    unless result.image mask == (expected.map String.toNat!).toFinset do
      throw (IO.userError "Unexpected oriented splits")
  else
    throw (IO.userError "Invalid reference taxon")

def batch : IO Unit := do
  let stdin ← IO.getStdin
  let mut seen := false
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    check line.trimAscii.toString
    seen := true
  unless seen do throw (IO.userError "Expected fixtures on stdin")
  IO.println "PASS integer reconstruction in Lean"

end AnomalyScore.Smoke

def main : IO Unit := AnomalyScore.Smoke.batch
