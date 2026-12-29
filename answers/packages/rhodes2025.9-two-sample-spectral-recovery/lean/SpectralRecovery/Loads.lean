module

public import SpectralRecovery.PacketData

set_option autoImplicit false

@[expose] public section

namespace SpectralRecovery.Packets
noncomputable section
open scoped Classical

open Finset

namespace Batch

variable {P E F : Type} [Fintype P] [LinearOrder P] {n : ℕ} (B : Batch P)

private lemma residual {x : P → E} {i k : P} (hik : i < k) (h : x i = x k) :
    B.load x k < B.load x i := by
  apply sum_lt_sum
  · intro j _
    rw [h]
    have hj := B.room j
    unfold left
    have lt : j < i → j < k := fun hji => lt_trans hji hik
    split_ifs <;> first | omega | grind
  · refine ⟨i, mem_univ i, ?_⟩
    simpa [h,left,hik] using (show 1 < B.size i from lt_of_lt_of_le (by decide) (B.room i))

private lemma anchors {x : P → Fin n} {y : P → F} {a : Fin n → P}
    (hx : B.Ordered x a) (h : B.load x = B.load y) :
    Function.Injective (fun b => y (a b)) := by
  have ne (b c : Fin n) (bc : b < c) : y (a b) ≠ y (a c) := by
    have hac : a b < a c := by
      by_contra! e
      have := hx.2.1 e
      simp only [hx.1] at this
      exact bc.not_ge this
    have le := hx.2.2.2 bc.le
    change B.load x (a b) ≤ B.load x (a c) at le
    rw [h] at le
    exact fun e => le.not_gt (B.residual hac e)
  intro b c e
  exact le_antisymm (le_of_not_gt (fun h => ne c b h e.symm))
    (le_of_not_gt (fun h => ne b c h e))

private def weight (b : Fin n) := n + 1 + b.val

private def charge (a : Fin n → P) (y : P → F) (i : P) :=
  ∑ b, weight b * (if y i = y (a b) then B.left (a b) i else 0)

private lemma charge_sum (a : Fin n → P) (y : P → F) :
    ∑ i, B.charge a y i = ∑ b, weight b * B.load y (a b) := by
  unfold charge load
  simp_rw [Finset.mul_sum]
  rw [sum_comm]

private lemma at_anchor (a : Fin n → P) (y : P → F) (i : P)
    (h : Function.Injective (fun b => y (a b))) (b : Fin n) (mem : y i = y (a b)) :
    B.charge a y i = weight b * B.left (a b) i := by
  unfold charge
  rw [sum_eq_single_of_mem b (mem_univ b)]
  · rw [ite_eq_left mem]
  intro c _ ne
  have : y i ≠ y (a c) := fun e => ne (h (e.symm.trans mem))
  simp [this]

private lemma charge_target {x : P → Fin n} {a : Fin n → P} (hx : B.Ordered x a) (i : P) :
    B.charge a x i = weight (x i) * B.size i := by
  have inj : Function.Injective (fun b => x (a b)) :=
    fun b c e => (hx.1 b).symm.trans (e.trans (hx.1 c))
  rw [B.at_anchor a x i inj (x i) (hx.1 _).symm, left, ite_eq_right (hx.2.2.1 i).not_gt]

private lemma charge_strict {x : P → Fin n} {y : P → F} {a : Fin n → P}
    (hx : B.Ordered x a) (inj : Function.Injective (fun b => y (a b))) (i : P)
    (bad : y i ≠ y (a (x i))) : B.charge a y i < B.charge a x i := by
  rw [B.charge_target hx]
  have hi := B.room i
  by_cases e : ∃ b, y i = y (a b)
  · obtain ⟨b,hb⟩ := e
    rw [B.at_anchor a y i inj b hb, left]
    split
    · have hh := Nat.mul_le_mul_left (weight (x i)) hi
      unfold weight at *
      omega
    · next h =>
      have bl := hx.2.1 (not_lt.mp h)
      rw [hx.1 b] at bl
      have ne : b ≠ x i := fun e => bad (e ▸ hb)
      have lt : weight b < weight (x i) := by
        have l : b.val < (x i).val := (show b < x i from lt_of_le_of_ne bl ne)
        unfold weight
        omega
      exact Nat.mul_lt_mul_of_pos_right lt (by omega)
  · push Not at e
    simp only [charge, e, ↓reduceIte, mul_zero, sum_const_zero]
    exact Nat.mul_pos (by unfold weight; omega) (by omega)

/-- `lem:occupancy` Sorted packet groups can be recognized just from their chronological loads. -/
theorem load_classes (x : P → Fin n) (a : Fin n → P) (y : P → F)
    (hx : B.Ordered x a) (h : B.load x = B.load y) :
    Function.Injective (fun b => y (a b)) ∧ ∀ i, y i = y (a (x i)) := by
  have inj := B.anchors hx h
  have le (i : P) (_ : i ∈ univ) : B.charge a y i ≤ B.charge a x i := by
    by_cases e : y i = y (a (x i))
    · rw [B.charge_target hx, B.at_anchor a y i inj _ e, left, ite_eq_right (hx.2.2.1 i).not_gt]
    · exact (B.charge_strict hx inj i e).le
  have eq : ∑ i, B.charge a y i = ∑ i, B.charge a x i := by
    rw [B.charge_sum, B.charge_sum,h]
  refine ⟨inj,fun i => ?_⟩
  by_contra bad
  exact (B.charge_strict hx inj i bad).ne ((sum_eq_sum_iff_of_le le).mp eq i (mem_univ i))

/-- `lem:occupancy` The first adjacent drops within a packet recover the rate and current population load. -/
theorem slope_load (x : P → E) (y : P → F) (r t : P → ℝ)
    (hr : ∀ i, 0 < r i) (h : B.slope x r = B.slope y t) :
    r = t ∧ B.load x = B.load y := by
  have h₀ (i : P) : r i * ((B.load x i:ℝ) - 1) = t i * ((B.load y i:ℝ) - 1) := by
    simpa [slope] using congrFun h ⟨i,⟨0,by have := B.room i; omega⟩⟩
  have rate : r = t := by
    funext i
    have h₁ := congrFun h ⟨i,⟨1,by have := B.room i; omega⟩⟩
    simp only [slope,Nat.cast_one] at h₁
    linarith [h₀ i]
  subst t
  refine ⟨rfl,?_⟩
  funext i
  exact_mod_cast sub_left_inj.mp (mul_left_cancel₀ (hr i).ne' (h₀ i))

end Batch

end
end SpectralRecovery.Packets
