module

public import ThinBinets.Signs
public import ThinBinets.Ranks

set_option autoImplicit false

@[expose] public section

namespace ThinBinets
noncomputable section
open scoped Classical
open Finset Function

variable {X : Type} [Fintype X]

theorem choose_bit (f : (X → Bool) → ℝ) (S : Finset X) (a : X → Bool)
    {i : X} (hi : i ∉ S) :
    ∃ b, partialMean f S a ≤ partialMean f (insert i S) (update a i b) := by
  let term (b : Bool) (σ : X → Bool) := f fun x =>
    if x ∈ insert i S then update a i b x else σ x
  let orig (σ : X → Bool) := f fun x => if x ∈ S then a x else σ x
  have eq (σ) : orig σ = term (σ i) σ := by
    apply congrArg f
    funext x
    by_cases e : x = i
    · subst x
      simp [hi]
    simp [e]
  have eq' (σ : X → Bool) : orig (swapBit i σ) = term (!(σ i)) σ := by
    apply congrArg f
    funext x
    by_cases e : x = i
    · subst x
      simp [hi,swapBit]
    simp [e,swapBit,Ne.symm e]
  have sum := paired_sum orig _ (flip_flip i)
  have flip (σ) : orig σ + orig (swapBit i σ) = term false σ + term true σ := by
    rw [eq',eq]
    cases σ i <;> simp [add_comm]
  simp only [flip,sum_add_distrib] at sum
  by_cases q : (∑ σ, orig σ) ≤ ∑ σ, term false σ
  · exact ⟨false,q⟩
  exact ⟨true,show (∑ σ, orig σ) ≤ ∑ σ, term true σ from by linarith⟩

/-- `lem:expose` Conditional choices reach at least the average value of any Boolean objective. -/
theorem expose_bits (f : (X → Bool) → ℝ) :
    ∃ a, Exposure f univ a ∧ (∑ σ, f σ) ≤ FieldSize (X → Bool) * f a := by
  have aux (S : Finset X) : ∃ a, Exposure f S a ∧ (∑ σ, f σ) ≤ partialMean f S a := by
    induction S using Finset.induction_on with
    | empty => exact ⟨_,Exposure.start,by simp [partialMean]⟩
    | @insert i S hi ih =>
      obtain ⟨a,h,p⟩ := ih
      obtain ⟨b,e⟩ := choose_bit f S a hi
      exact ⟨_,Exposure.step h hi e,p.trans e⟩
  obtain ⟨a,h,u⟩ := aux univ
  exact ⟨a,h,by simpa [FieldSize,partialMean,nsmul_eq_mul] using u⟩

theorem key_compare (σ : X → Fin 3) (o : Fin 3) (f : X → ℕ) (x y : X) :
    sortKey σ o f x < sortKey σ o f y ↔
      (σ x + o).val < (σ y + o).val ∨ (σ x + o).val = (σ y + o).val ∧ f x < f y := by
  rw [← rank_iff f x y]
  have hx := rank_lt f x
  have hy := rank_lt f y
  unfold sortKey rotateRank
  rcases lt_trichotomy (σ x + o).val (σ y + o).val with a|a|a
  · have q := Nat.mul_le_mul_right (Fintype.card X) a
    rw [Nat.succ_mul] at q
    omega
  · rw [a]
    simp
  · have q := Nat.mul_le_mul_right (Fintype.card X) a
    rw [Nat.succ_mul] at q
    omega

theorem key_inj (σ : X → Fin 3) (o : Fin 3) {f : X → ℕ} (h : Injective f) :
    Injective (sortKey σ o f) := by
  intro x y e
  have ne := (mt (key_compare σ o f x y).mpr (not_lt_of_ge e.ge))
  have ne' := (mt (key_compare σ o f y x).mpr (not_lt_of_ge e.le))
  exact h (by omega)

def flux (D : X → X → ℝ) (σ : X → Bool) (x y : X) :=
  if σ x then 0 else if σ y then
    (if 0 ≤ partSum (fun z => D x z - D z x) σ then D x y else -D x y) else 0

theorem flux_sum (D : X → X → ℝ) (σ : X → Bool) :
    (∑ x, ∑ y, cycleWeight (tier D σ x) (tier D σ y) * D x y) = benefit D σ := by
  let B := fun x y => flux D σ x y
  let G := fun x y => if σ x then 0 else if σ y then
    (if 0 ≤ partSum (fun z => D x z - D z x) σ then D y x else -D y x) else 0
  have point (x y) : cycleWeight (tier D σ x) (tier D σ y) * D x y = B x y - G y x := by
    unfold tier B flux G
    cases hx : σ x <;> cases hy : σ y <;>
      split_ifs <;> norm_num [cycleWeight]
  simp only [point,sum_sub_distrib]
  rw [sum_comm (f:=fun x y => G y x),← sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  unfold outer
  by_cases hx : σ x
  · simp [B,flux,G,hx]
  by_cases l : 0 ≤ partSum (fun z => D x z - D z x) σ
  · simp [B,flux,G,hx,l,abs_of_nonneg l]
    unfold partSum
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by split <;> simp)
  simp [B,flux,G,hx,l,abs_of_neg (lt_of_not_ge l)]
  unfold partSum
  rw [← sum_sub_distrib,← sum_neg_distrib]
  exact sum_congr rfl (fun _ _ => by split <;> ring)

end
end ThinBinets
