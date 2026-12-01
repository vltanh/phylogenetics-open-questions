module
public import Mathlib
public section

namespace QuartetBayes
open scoped BigOperators

abbrev Sides (n : ℕ) := Finset (Finset (Fin n))
abbrev Quartet (n : ℕ) := Finset (Finset (Fin n))

def Binary {n : ℕ} (anchor : Fin n) (S : Sides n) : Prop :=
  S.card = n-3 ∧ (∀ c ∈ S, anchor ∉ c ∧ 2 ≤ c.card ∧ c.card + 2 ≤ n) ∧
    ∀ a ∈ S, ∀ b ∈ S, a ⊆ b ∨ b ⊆ a ∨ Disjoint a b

def Displays {n : ℕ} (S : Sides n) (q : Quartet n) : Prop :=
  ∃ a b : Finset (Fin n), q = {a,b} ∧ a.card = 2 ∧ b.card = 2 ∧ Disjoint a b ∧
    ∃ c ∈ S, (a ⊆ c ∧ Disjoint b c) ∨ (b ⊆ c ∧ Disjoint a c)

noncomputable def qs {n : ℕ} (S : Sides n) : Finset (Quartet n) := by
  classical exact Finset.univ.filter (Displays S)

noncomputable def twoLoss {n : ℕ} (a b : Sides n) : ℝ :=
  (((qs a \ qs b).card : ℝ) + ((qs b \ qs a).card : ℝ))/2

noncomputable def risk {n m : ℕ} (w : Fin m → ℝ) (profile : Fin m → Sides n)
    (S : Sides n) : ℝ := ∑ i, w i * twoLoss S (profile i)

noncomputable def agree {n m : ℕ} (w : Fin m → ℝ) (profile : Fin m → Sides n)
    (S : Sides n) : ℝ :=
  ∑ q ∈ qs S, ∑ i, if q ∈ qs (profile i) then w i else 0

end QuartetBayes
