module

public import FitchEditing.Editing
public meta import FitchEditing.ModelDefs

@[expose] public section

open FitchEditing

def cycle3 : Rel (Fin 3) := fun i j => i + 1 == j

def tips : (combShape 2).Leaf → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def candidate : Cotree (combShape 2) := .fork .series .tip (.fork .forward .tip .tip)

def main : IO Unit := do
  let T := pull tips cycle3
  let rates : List (Weight (Fin 3)) := [fun _ _ => 1, fun i j => i.val + j.val]
  for w in rates do
    let prices := pull tips w
    let d := round T prices candidate
    IO.println s!"{literalCost T prices candidate} {editCost T prices d} {backwardCost T prices d}"
    for p in [Equiv.refl (Fin 3), Equiv.swap (0 : Fin 3) 1] do
      let R := inOrder p
      IO.println s!"{charge cycle3 R w} {difference cycle3 R w} {difference R cycle3 w} {reversals cycle3 w p}"
