module
public import SparseSP.Loss
@[expose] public noncomputable section
namespace SparseSP
open Finset

theorem increment (z g : ℝ) (l : -1 ≤ g) (r : g ≤ 1) :
    (max 0 (z+g))^2 ≤ (max 0 z)^2 + 2 * (max 0 z) * g + 1 := by
  have inc : max 0 (z+g) ≤ max 0 (max 0 z + g) :=
    max_le_max le_rfl (add_le_add_left (le_max_right _ _) _)
  have pos : 0 ≤ max 0 (z+g) := le_max_left _ _
  have small : g^2 ≤ 1 := by nlinarith
  rcases le_total (max 0 z + g) 0 with le|le
  · rw [max_eq_left le] at inc
    rw [le_antisymm inc pos]
    nlinarith [sq_nonneg (max 0 z + g)]
  · rw [max_eq_right le] at inc
    nlinarith [pow_le_pow_left₀ pos inc 2]

theorem potential {I : Type} [Fintype I] (z g : I → ℝ)
    (l : ∀ i, -1 ≤ g i) (r : ∀ i, g i ≤ 1)
    (oracle : ∑ i, max 0 (z i) * g i ≤ 0) :
    ∑ i, (max 0 (z i + g i))^2 ≤ ∑ i, (max 0 (z i))^2 + Fintype.card I := by
  refine (sum_le_sum (fun i _ => increment (z i) (g i) (l i) (r i))).trans ?_
  simp only [sum_add_distrib,mul_assoc,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one]
  linarith

theorem target {I : Type} [Fintype I] (z g : ℕ → I → ℝ)
    (init : ∀ i, z 0 i = 0) (step : ∀ j i, z (j+1) i = z j i + g j i)
    (l : ∀ j i, -1 ≤ g j i) (r : ∀ j i, g j i ≤ 1)
    (oracle : ∀ j, ∑ i, max 0 (z j i) * g j i ≤ 0)
    (T : ℕ) (h : ℝ) (pos : 0 ≤ h)
    (enough : (Fintype.card I : ℝ) ≤ T*h^2) (i : I) :
    z T i ≤ T*h := by
  have bound (j : ℕ) : ∑ k, (max 0 (z j k))^2 ≤ (j:ℝ) * Fintype.card I := by
    induction j with
    | zero => simp [init]
    | succ j ih =>
      simp only [step]
      apply (potential _ _ (l j) (r j) (oracle j)).trans
      push_cast
      linarith
  have single := single_le_sum (f := fun k => (max 0 (z T k))^2)
    (fun k _ => sq_nonneg _) (mem_univ i)
  have le := (single.trans (bound T)).trans (mul_le_mul_of_nonneg_left enough
    (Nat.cast_nonneg T))
  have rhs : 0 ≤ (T:ℝ) * h := by positivity
  apply (le_max_right (0:ℝ) (z T i)).trans
  nlinarith

theorem round_one {I : Type} [Fintype I] (p c : I → ℝ) (h : ℝ)
    (non : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) (cap : ∑ i, p i * c i ≤ h) :
    ∃ i, 0 < p i ∧ c i ≤ h := by
  by_contra! bad
  have ex : ∃ i, 0 < p i := by
    by_contra! fail
    have eq : ∀ i, p i = 0 := fun i => le_antisymm (fail i) (non i)
    simp [eq] at mass
  have lt : ∑ i, p i * h < ∑ i, p i * c i := by
    apply sum_lt_sum
    · intro i _
      rcases eq_or_lt_of_le (non i) with z|pos
      · rw [← z,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (bad i pos).le pos.le
    · obtain ⟨i,pos⟩ := ex
      exact ⟨i,mem_univ _,mul_lt_mul_of_pos_left (bad i pos) pos⟩
  rw [← sum_mul,mass,one_mul] at lt
  exact not_lt_of_ge cap lt

end SparseSP
