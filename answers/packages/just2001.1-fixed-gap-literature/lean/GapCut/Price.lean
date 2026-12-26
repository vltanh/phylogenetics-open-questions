module
public import GapCut.Model
public import GapCut.Decode
@[expose] public noncomputable section
namespace GapCut
open Finset
open scoped Classical

theorem run (H : ℕ → ℝ) (g : ℝ) (hg : 0 ≤ g) (minH : ∀ j, 0 < j → g ≤ H j)
    (L R : Finset ℕ) (sizeEq : L.card = R.card) (r : List ℕ) (h : covers L R r) :
    g*(1-eqv L R) ≤ charged H r := by
  obtain ⟨pos,sum⟩ := h
  cases r with
  | nil =>
    have z : L = R := by
      apply eq_of_subset_of_card_le _ sizeEq.ge
      by_contra hn
      have t := card_pos.mpr (sdiff_nonempty.mpr hn)
      simp at sum
      omega
    simp [charged,eqv,z]
  | cons a t =>
    have m := minH a (pos a (by simp))
    have tail : 0 ≤ (t.map H).sum := by
      apply List.sum_nonneg
      intro j hj
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
      exact hg.trans (minH i (pos i (by simp [hi])))
    simp only [charged, List.map_cons, List.sum_cons,eqv]
    split <;> linarith

variable {A V : Type} [Fintype V]

theorem gapBound (x y : V → Finset ℕ) (H : ℕ → ℝ) (g : ℝ)
    (R : Finset ℕ → Finset ℕ → List ℕ) (hg : 0 ≤ g) (minH : ∀ j, 0 < j → g ≤ H j)
    (len : ℕ) (hx : ∀ i, (x i).card = len) (hy : ∀ i, (y i).card = len)
    (valid : ∀ a c : Finset ℕ, a.card = len → c.card = len → covers a c (R a c)) :
    gap x y g ≤ gapPrice x y H R := by
  have low (a : Finset ℕ) (ha : a.card = len) :
      g*rows x y (fun c => 1-eqv a c) ≤ rows x y (fun c => charged H (R a c)) := by
    unfold rows
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_add]
    exact add_le_add
      (run H g hg minH a (x i) (ha.trans (hx i).symm) _ (valid _ _ ha (hx i)))
      (run H g hg minH a (y i) (ha.trans (hy i).symm) _ (valid _ _ ha (hy i)))
  unfold gap gapPrice rows
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_add]
  exact add_le_add (low _ (hx i)) (low _ (hy i))

theorem endPrice (x y : V → Bool) (H : ℕ → ℝ) (d : ℕ) :
    gapPrice x y H (ends d) = gap x y (H d) := by
  have t : ∀ a c : Bool, charged H (ends d a c) = H d * (1-eqv a c) := by
    intro a c
    by_cases h : a = c <;> simp [ends,charged,eqv,h]
  simp only [gapPrice,gap,rows,t,mul_sum,mul_add]

end GapCut
