module

public import ThreeBlob.TestDefs
import all ThreeBlob.TestDefs

@[expose] public section

open ThreeBlob

def parseTriple (row : String) : IO Distances := do
  let [a,b,c] := row.splitOn ","
    | throw (IO.userError "Expected three distances")
  return ((a.toNat! : ℚ), (b.toNat! : ℚ), (c.toNat! : ℚ))

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut seen := false
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let expected :: data := line.trimAscii.toString.splitOn " "
      | throw (IO.userError "Malformed fixture")
    unless expected == "0" || expected == "1" do
      throw (IO.userError "Invalid decision")
    let rows ← data.mapM parseTriple
    unless cartesian rows == (expected == "1") do
      throw (IO.userError "Unexpected Cartesian decision")
    seen := true
  unless seen do throw (IO.userError "No fixtures")
  IO.println "PASS exact rational support test in Lean"
