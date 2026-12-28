module

public import BiconvexInput.Defs

@[expose] public section
namespace BiconvexInput

abbrev Twin (n : ℕ) := Fin n × Bool

def turn (s b : Bool) : Bool := if b then !s else s

def switchRow {p q : ℕ} (F : Fin p × Fin q → Bool)
    (x : Twin p) (j : Fin q) : Twin q := (j,turn x.2 (F (x.1,j)))

def switchCol {p q : ℕ} (F : Fin p × Fin q → Bool)
    (y : Twin q) : Option (Fin p) → Option (Twin p)
  | none => none
  | some i => some (i,turn y.2 (F (i,y.1)))

def twinGraph {p q : ℕ} (F : Fin p × Fin q → Bool) :
    BiGraph (Option (Twin p)) (Twin q)
  | none, _ => True
  | some x, y => y.2 = turn x.2 (F (x.1,y.1))

def blank (p q : ℕ) : Fin p × Fin q → Bool := fun _ => false

def toggle {p q : ℕ} (k : Fin p × Fin q) : Fin p × Fin q → Bool :=
  fun z => decide (z = k)

def blockRow {p : ℕ} : Option (Twin p) → ℕ
  | none => p
  | some x => if x.2 then p + 1 + x.1.val else x.1.val

def blockCol {q : ℕ} (y : Twin q) : ℕ :=
  if y.2 then q + y.1.val else y.1.val

def twinLabel {n : ℕ} (x : Twin n) : ℕ := 2*x.1.val + if x.2 then 1 else 0

def rowLabel {p : ℕ} : Option (Twin p) → ℕ
  | none => 0
  | some x => twinLabel x + 1

end BiconvexInput
