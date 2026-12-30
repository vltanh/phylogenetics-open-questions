module

public import IndexSpectra.Count
public meta import IndexSpectra.AlgorithmDefs

@[expose] public section

open IndexSpectra

def description : Tree → String
  | .leaf => "."
  | .fork a b => "(" ++ description a ++ description b ++ ")"

def main : IO Unit := do
  for n in [:66] do
    for k in [:n+2] do
      let output := match witness n k with
        | none => "none"
        | some t => description t
      IO.println s!"{n} {k} {valueCount n} {output}"
