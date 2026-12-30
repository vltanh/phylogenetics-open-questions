import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace SelectiveAlignment

noncomputable section
open Classical

structure Residue (m : ℕ) where
  row : Fin m
  position : ℕ
  deriving DecidableEq

abbrev Column (m : ℕ) := Finset (Residue m)
abbrev Family (m : ℕ) := Finset (Column m)

def ValidColumn {m : ℕ} (C : Column m) : Prop :=
  C.Nonempty ∧ ∀ r ∈ C, ∀ s ∈ C, r.row = s.row → r = s

def StrictOrder {m : ℕ} (columns : List (Column m)) : Prop :=
  ∀ i j : Fin columns.length, i.val < j.val →
    ∀ r ∈ columns.get i, ∀ s ∈ columns.get j,
      r.row = s.row → r.position < s.position

def Compatible {m : ℕ} (U : Family m) : Prop :=
  (∀ C ∈ U, ValidColumn C) ∧ ∃ columns : List (Column m),
    columns.Nodup ∧ columns.toFinset = U ∧ StrictOrder columns

def FullAlignment {m : ℕ} (length : Fin m → ℕ) (columns : List (Column m)) : Prop :=
  (∀ C ∈ columns, ValidColumn C) ∧ StrictOrder columns ∧
    ∀ r : Residue m, (∃ C ∈ columns, r ∈ C) ↔ r.position < length r.row

def OrderArc {m : ℕ} (C D : Column m) : Prop :=
  C ≠ D ∧ ∃ r ∈ C, ∃ s ∈ D, r.row = s.row ∧ r.position ≤ s.position

def CycleOfLength {m : ℕ} (U : Family m) (k : ℕ) : Prop :=
  2 ≤ k ∧ ∃ vertices : List (Column m),
    vertices.length = k ∧ vertices.Nodup ∧ vertices.toFinset ⊆ U ∧
      ∀ i : Fin vertices.length,
        OrderArc (vertices.get i)
          (vertices.get ⟨(i.val + 1) % vertices.length,
            Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

def Reaches {m : ℕ} (U : Family m) (C D : Column m) : Prop :=
  Relation.ReflTransGen (fun X Y => X ∈ U ∧ Y ∈ U ∧ OrderArc X Y) C D

def Component {m : ℕ} (U : Family m) (C : Column m) : Family m :=
  U.filter fun D => Reaches U C D ∧ Reaches U D C

def Components {m : ℕ} (U : Family m) : Finset (Family m) :=
  U.image (Component U)

def JointRows {m : ℕ} (U : Family m) : Finset (Fin m) :=
  Finset.univ.filter fun i =>
    ∃ C ∈ U, ∃ D ∈ U, C ≠ D ∧
      (∃ r ∈ C, r.row = i) ∧ (∃ s ∈ D, s.row = i)

inductive HubVertex (m : ℕ) where
  | candidate : Column m → HubVertex m
  | position : Residue m → HubVertex m

def Occupied {m : ℕ} (U : Family m) (r : Residue m) : Prop :=
  ∃ C ∈ U, r ∈ C

def HubArc {m : ℕ} (U : Family m) : HubVertex m → HubVertex m → Prop
  | .candidate C, .position r => C ∈ U ∧ r ∈ C
  | .position r, .candidate C => C ∈ U ∧ r ∈ C
  | .position r, .position s =>
      Occupied U r ∧ Occupied U s ∧ r.row = s.row ∧ r.position < s.position ∧
        ¬ ∃ t : Residue m, Occupied U t ∧ t.row = r.row ∧
          r.position < t.position ∧ t.position < s.position
  | .candidate _, .candidate _ => False

def Supports {m : ℕ} {α : Type} [Fintype α]
    (truth : α → List (Column m)) (weight : α → ℝ) (C : Column m) : ℝ :=
  ∑ a : α, if C ∈ truth a then weight a else 0

def ActiveCount {m : ℕ} (truth : List (Column m)) : ℝ :=
  ∑ C ∈ truth.toFinset.filter (fun C => 2 ≤ C.card), (C.card : ℝ)

def SelectCount {m : ℕ} (U : Family m) : ℝ :=
  ∑ C ∈ U, (C.card : ℝ)

def ExactCount {m : ℕ} (U : Family m) (truth : List (Column m)) : ℝ :=
  ∑ C ∈ U.filter (fun C => C ∈ truth), (C.card : ℝ)

def Loss {m : ℕ} (penalty : ℝ) (U : Family m) (truth : List (Column m)) : ℝ :=
  ActiveCount truth - ExactCount U truth +
    penalty * (SelectCount U - ExactCount U truth)

def Gain {m : ℕ} (penalty : ℝ) (support : Column m → ℝ) (C : Column m) : ℝ :=
  (C.card : ℝ) * ((1 + penalty) * support C - penalty)

end
end SelectiveAlignment
