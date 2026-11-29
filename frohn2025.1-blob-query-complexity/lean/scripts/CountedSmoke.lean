module

public import BlobQueries.ExpansionDefs

@[expose] public section

namespace BlobQueries.CountedSmoke

def testInterface : QueryInterface Unit Nat Nat Nat where
  branches := fun _ => [0, 1, 2]
  branches_nodup := fun _ => by decide
  request := fun _ _ _ _ => 0
  tests := fun _ _ => ⟨[10, 11], [12, 13]⟩
  child := fun _ _ => ()
  pivotAnswer := fun _ => 0
  strongAnswer := fun _ branch => 100 + branch

def testOracle : Nat → Answer
  | 21 | 30 => .second
  | _ => .first

def testExpansion : ExpansionPlan Nat Nat :=
  .branch [20, 21] 20
    (.branch [22, 23] 22 .nil .nil)
    (.branch [30] 30 .nil .nil)

def testProgram : OracleProgram Nat Nat :=
  programReconstruction testInterface (fun _ => 4) (fun _ _ => ())
    (fun _ _ _ => testExpansion)
    (fun state (_item : Nat) _ removed => state + removed.length + 1) [0, 1] 0

/-- Check the effectful interpreter against the proved pure trace semantics.
The example exercises two insertions, a tournament, cached classification,
short-circuit side failure, and skipped/pursued expansion branches. -/
def check : IO Unit := do
  let actualCalls ← IO.mkRef ([] : List Nat)
  let actual ← runOracleIO (fun q => do
    actualCalls.modify (q :: ·)
    pure (testOracle q)) testProgram
  let issued := (← actualCalls.get).reverse
  let reference := evalOracle testOracle testProgram
  let oneStage := [0, 10, 11, 12, 13, 20, 21, 22, 23, 30]
  unless actual.value = 6 && actual.value = reference.value do
    throw (IO.userError "Counted interpreter returned the wrong state")
  unless actual.queries = reference.queries && issued = actual.queries do
    throw (IO.userError "Effectful calls do not match the certified query trace")
  unless issued = oneStage ++ oneStage do
    throw (IO.userError "Unexpected duplicate classification or expansion request")
  IO.println "PASS: 20 effectful requests match the complete certified trace and returned state."

end BlobQueries.CountedSmoke

def main : IO Unit := BlobQueries.CountedSmoke.check
