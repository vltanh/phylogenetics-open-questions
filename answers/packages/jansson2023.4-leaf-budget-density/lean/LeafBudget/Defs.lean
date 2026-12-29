module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Rat
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace LeafBudgetChallenge

structure Triplet where
  left : ℕ
  right : ℕ
  out : ℕ
  deriving DecidableEq

def Proper (t : Triplet) : Prop :=
  t.left ≠ t.right ∧ t.left ≠ t.out ∧ t.right ≠ t.out

def support (t : Triplet) : Finset ℕ := {t.left, t.right, t.out}

def Laminar (H : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ H, ∀ B ∈ H, A ⊆ B ∨ B ⊆ A ∨ Disjoint A B

def TreeOn (S : Finset ℕ) (H : Finset (Finset ℕ)) : Prop :=
  S.Nonempty ∧ S ∈ H ∧
  (∀ x ∈ S, {x} ∈ H) ∧
  (∀ C ∈ H, C.Nonempty ∧ C ⊆ S) ∧ Laminar H

def Displays (S : Finset ℕ) (H : Finset (Finset ℕ)) (t : Triplet) : Prop :=
  support t ⊆ S ∧ ∃ C ∈ H, t.left ∈ C ∧ t.right ∈ C ∧ t.out ∉ C

def restrict (H : Finset (Finset ℕ)) (S : Finset ℕ) : Finset (Finset ℕ) :=
  (H.image (fun C => C ∩ S)).filter Finset.Nonempty

def complete (S : Finset ℕ) (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  insert S (F ∪ S.image (fun x => {x}))

def suffixes (S : Finset ℕ) : Finset (Finset ℕ) :=
  S.image (fun j => S.filter (fun x => j ≤ x))

def caterpillar (S : Finset ℕ) : Finset (Finset ℕ) := complete S (suffixes S)

noncomputable def score {ι : Type*} (I : Finset ι) (t : ι → Triplet)
    (w : ι → ℚ) (S : Finset ℕ) (H : Finset (Finset ℕ)) : ℚ := by
  classical
  exact ∑ i ∈ I, if Displays S H (t i) then w i else 0

noncomputable def mass {ι : Type*} (I : Finset ι) (t : ι → Triplet)
    (w : ι → ℚ) (S : Finset ℕ) : ℚ := by
  classical
  exact ∑ i ∈ I, if support (t i) ⊆ S then w i else 0

noncomputable def hyperMass {ι : Type*} (I : Finset ι) (e : ι → Finset ℕ)
    (w : ι → ℚ) (S : Finset ℕ) : ℚ := by
  classical
  exact ∑ i ∈ I, if e i ⊆ S then w i else 0

def Compatible {ι : Type*} (I : Finset ι) (t : ι → Triplet)
    (U : Finset ℕ) (H : Finset (Finset ℕ)) : Prop :=
  TreeOn U H ∧ ∀ i ∈ I, Proper (t i) ∧ Displays U H (t i)

def BudgetFeasible (U : Finset ℕ) (k : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ U ∧ S.card = k ∧ S.Nonempty

def PairTriplet (p : ℕ × ℕ) : Triplet := ⟨p.1 + 1, p.2 + 1, 0⟩

def lift (V : Finset ℕ) : Finset ℕ := insert 0 (V.image Nat.succ)

def unlift (S : Finset ℕ) : Finset ℕ := (S.erase 0).image Nat.pred

noncomputable def edgeMass (E : Finset (ℕ × ℕ)) (w : (ℕ × ℕ) → ℚ)
    (V : Finset ℕ) : ℚ := by
  classical
  exact ∑ p ∈ E, if p.1 ∈ V ∧ p.2 ∈ V then w p else 0

end LeafBudgetChallenge

namespace LeafBudget
export LeafBudgetChallenge (Triplet Proper support Laminar TreeOn Displays restrict complete
  suffixes caterpillar score mass hyperMass Compatible BudgetFeasible PairTriplet lift unlift edgeMass)
end LeafBudget
