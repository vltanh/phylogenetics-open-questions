import LevelOneCover

open LevelOneCover LevelOneCover.Network

private def verify (name : String) (pass : Bool) : IO Unit := do
  unless pass do throw (IO.userError s!"Failed {name}")
  IO.println s!"Passed {name}"

private def shortGall : Network :=
  ⟨3, {(3,4), (3,5), (4,0), (4,6), (6,1), (6,5), (5,2)}⟩

private def longGall : Network :=
  ⟨4, {(4,5), (4,8), (5,0), (5,6), (6,1), (6,7), (7,2), (7,8), (8,3)}⟩

def main : IO Unit := do
  verify "single label" (maskTest false ⟨0,∅⟩)
  verify "short gall" (maskTest false shortGall && shortGall.localTest &&
    routedTest true shortGall && coverTest false shortGall)
  verify "long gall" (!maskTest false longGall && !longGall.localTest)
  verify "strict cut" (!maskTest false Counter.fan)
  verify "permissive cut" (maskTest true Counter.fan)
  verify "stack obstruction" (!maskTest false Counter.stack)
  verify "quartet" (!pairTest Counter.stack.arcs.card Counter.stack Counter.quartet)
