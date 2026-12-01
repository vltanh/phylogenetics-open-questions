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

namespace QuartetBayesChallenge
open QuartetBayes
open scoped BigOperators

theorem binaryCount {n : ℕ} (hn : 4 ≤ n) (a : Fin n) (S : Sides n)
    (hS : Binary a S) : (qs S).card = n.choose 4 := by
  sorry

theorem riskIdentity {n m : ℕ} (w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (P : Fin m → Sides n) (S : Sides n) :
    risk w P S = (((qs S).card : ℝ) + ∑ i, w i * ((qs (P i)).card : ℝ))/2 -
      agree w P S := by
  sorry

theorem binaryIdentity {n m : ℕ} (hn : 4 ≤ n) (a : Fin n) (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) (P : Fin m → Sides n)
    (hP : ∀ i, Binary a (P i)) (S : Sides n) (hS : Binary a S) :
    risk w P S = (n.choose 4 : ℝ) - agree w P S := by
  sorry

theorem starOnFour (a : Fin 4) (S : Sides 4) (hS : Binary a S) :
    twoLoss ∅ S = 1/2 := by
  sorry

end QuartetBayesChallenge
