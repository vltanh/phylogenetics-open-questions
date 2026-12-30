module

public import SprtaAugmentation.Network
public import SprtaAugmentation.Display
public meta import SprtaAugmentation.NetworkDefs
public meta import SprtaAugmentation.DisplayDefs

@[expose] public section

open SprtaAugmentation

def fixture : Tree String Nat :=
  .fork "r" [] []
    (.fork "x" [1] [] (.tip "a" [2] [0]) (.tip "b" [3] []))
    (.fork "y" [0] [] (.tip "c" [] [1, 2]) (.tip "d" [] [3]))

def renderNode : Node String Nat → String
  | .stem => "#"
  | .up x => "U:" ++ x
  | .low x => "L:" ++ x
  | .mid x => "M:" ++ x
  | .tail e => "T:" ++ toString e
  | .head e => "H:" ++ toString e

def renderTree : View String → String
  | .empty => "_"
  | .leaf x => "'" ++ x ++ "'"
  | .pair l r => "(" ++ renderTree l ++ "," ++ renderTree r ++ ")"

def main : IO Unit := do
  for a in fixture.script do
    let other := a.other.toList.map renderNode
    IO.println (String.intercalate " " (renderNode a.key :: renderNode a.parent :: other))
  for ids in [[], [0], [1], [2], [3], [2, 3]] do
    let on := fun e => ids.contains e
    IO.println (renderTree (fixture.display on) ++ ";")
    IO.println (renderTree (fixture.spr on) ++ ";")
