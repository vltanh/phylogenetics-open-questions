module

public import MissingSeparators.Growth
public meta import MissingSeparators.Extras

@[expose] public section

open MissingSeparators

def columns (n : ℕ) : List (Column n) :=
  [.source,.target] ++ (List.finRange n).flatMap (fun i => [.left i,.right i])

def rows (n : ℕ) : List (Row n) :=
  (List.finRange n).flatMap (fun i => [.start i,.middle i,.finish i]) ++
    (columns n).map Row.witness

def symbol : Option Bool → String
  | some true => "1"
  | some false => "0"
  | none => "?"

def main : IO Unit := do
  for n in [0,1,2,3,4] do
    for r in rows n do
      IO.println (String.join ((columns n).map (fun c => symbol (matrix r c))))
      IO.println (String.join ((columns n).map (fun c => symbol (some (completion r c)))))
    for i in List.finRange n do
      let f := fun j : Fin n => decide (j ≤ i)
      let selected := (List.finRange n).map (selectedVertex f)
      IO.println (String.join ((columns n).map (fun c =>
        if (c,false) ∈ selected then "X" else ".")))
