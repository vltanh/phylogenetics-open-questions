import Mathlib

open scoped BigOperators

namespace BarcodeDistance

variable {n L B : ℕ}

inductive Base where
  | a | c | g | t | gap
  deriving DecidableEq

abbrev Row (L : ℕ) := Fin L → Base
abbrev Stat := Fin 3

def comparable (x y : Base) : Prop := x ≠ .gap ∧ y ≠ .gap

def transition (x y : Base) : Prop :=
  (x = .a ∧ y = .g) ∨ (x = .g ∧ y = .a) ∨
    (x = .c ∧ y = .t) ∨ (x = .t ∧ y = .c)

noncomputable def siteStat (x y : Base) (s : Stat) : ℕ := by
  classical
  exact if s = 0 then (if comparable x y then 1 else 0)
    else if s = 1 then (if transition x y then 1 else 0)
    else if comparable x y ∧ x ≠ y ∧ ¬ transition x y then 1 else 0

noncomputable def raw (x y : Row L) (sites : List (Fin L)) (s : Stat) : ℕ :=
  (sites.map fun i => siteStat (x i) (y i) s).sum

noncomputable def weighted (x y : Row L) (w : Fin L → ℕ) (s : Stat) : ℕ :=
  ∑ i, w i * siteStat (x i) (y i) s

noncomputable def cached (rows : Fin n → Row L) (query : Row L) (w : Fin L → ℕ)
    (x y : Fin n ⊕ Unit) (s : Stat) : ℕ :=
  match x, y with
  | .inl i, .inl j => weighted (rows i) (rows j) w s
  | .inl i, .inr _ => weighted (rows i) query w s
  | .inr _, .inl j => weighted query (rows j) w s
  | .inr _, .inr _ => weighted query query w s

abbrev Edge (n : ℕ) := { qr : Fin n × Fin n // qr.1 < qr.2 }

def edgeCut (support : Finset (Fin n)) (query : Edge n) : ℕ :=
  if (query.val.1 ∈ support ↔ query.val.2 ∈ support) then 0 else 1

def separate (e q : Edge n) : ℕ :=
  edgeCut {e.val.1} q + edgeCut {e.val.2} q

def together (e q : Edge n) : ℕ :=
  edgeCut {e.val.1, e.val.2} q

def block (bits : Fin B → Edge n → Bool) (b : Fin B) (q : Edge n) : ℕ :=
  (B : ℕ) * ∑ e : Edge n, if bits b e then separate e q else together e q

end BarcodeDistance
