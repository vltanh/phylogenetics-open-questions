import ReverseIndices.Main

namespace ReverseIndices
noncomputable section
open scoped BigOperators Matrix

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem reverse_of_mix (A : Finset X) (h k : X → ℝ) (p : ℝ)
    (hh : LocalRow A h) (hk : LocalRow Aᶜ k) (hp : p ≠ 0) :
    reverseRow A (mix p h k) = h := by
  have hm := local_mix_mass A p h k hh hk
  have hu := lift_unique_nonzero A (mix p h k) h k p hh hk rfl hp
  simpa [reverseRow, hm, hp] using hu.symm

/-- The reverse of the source's unrooted Fair Proportion row is the cluster FP row. -/
theorem reverse_fp (A : Finset X) (hA : A.Nonempty) (hB : Aᶜ.Nonempty) :
    reverseRow A (fpSplitRow A) = uniformRow A := by
  exact reverse_of_mix A _ _ (1/2) (uniform_local A hA).1
    (uniform_local Aᶜ hB).1 (by norm_num)

/-- This is precisely the unequal side allocation in source equation (15). -/
theorem shapley_side_mass (A : Finset X) (hA : A.Nonempty) (hB : Aᶜ.Nonempty) :
    mass A (shapleySplitRow A) = (Aᶜ.card : ℝ) / Fintype.card X := by
  exact local_mix_mass A _ _ _ (uniform_local A hA).1 (uniform_local Aᶜ hB).1

theorem reverse_shapley (A : Finset X) (hA : A.Nonempty) (hB : Aᶜ.Nonempty) :
    reverseRow A (shapleySplitRow A) = uniformRow A := by
  letI : Nonempty X := ⟨hA.choose⟩
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
  have hb : (Aᶜ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr hB))
  exact reverse_of_mix A _ _ _ (uniform_local A hA).1 (uniform_local Aᶜ hB).1
    (div_ne_zero hb hn)

/-- Expansion into the literal Shapley split formula used in the source. -/
theorem shapley_formula (A : Finset X) (hA : A.Nonempty) (hB : Aᶜ.Nonempty) (x : X) :
    shapleySplitRow A x = if x ∈ A then
      (Aᶜ.card : ℝ) / ((Fintype.card X : ℝ) * A.card) else
      (A.card : ℝ) / ((Fintype.card X : ℝ) * Aᶜ.card) := by
  letI : Nonempty X := ⟨hA.choose⟩
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
  have ha : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr hA))
  have hb : (Aᶜ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr hB))
  have hc : (A.card : ℝ) + Aᶜ.card = Fintype.card X := by
    exact_mod_cast Finset.card_add_card_compl A
  by_cases hx : x ∈ A
  · simp [shapleySplitRow, mix, uniformRow, hx] <;>
      field_simp [hn, ha, hb] <;> ring
  · simp [shapleySplitRow, mix, uniformRow, hx] <;>
      field_simp [hn, ha, hb] <;> nlinarith

theorem cutCoeff_compl {E : Type*} (u v : E → X) (A : Finset X) (e : E) :
    cutCoeff u v Aᶜ e = cutCoeff u v A e := by
  by_cases hu : u e ∈ A <;> by_cases hv : v e ∈ A <;> simp [cutCoeff, hu, hv]

theorem cutValue_compl {E : Type*} [Fintype E] (u v : E → X)
    (A : Finset X) (t : E → ℝ) : cutValue u v Aᶜ t = cutValue u v A t := by
  simp only [cutValue, cutCoeff_compl]

theorem pauplinRow_compl {E : Type*} [Fintype E] (u v : E → X)
    (A : Finset X) (t : E → ℝ) : pauplinRow u v Aᶜ t = pauplinRow u v A t := by
  funext x
  simp only [pauplinRow, cutCoeff_compl]

/-- Each crossing pair contributes once to either side's coefficient sum. -/
theorem incident_cut_side {E : Type*} (u v : E → X) (hne : ∀ e, u e ≠ v e)
    (A : Finset X) (e : E) (z : ℝ) :
    (∑ x ∈ A, if u e = x ∨ v e = x then cutCoeff u v A e * z else 0) =
      cutCoeff u v A e * z := by
  have hs : ∀ x : X,
      (if u e = x ∨ v e = x then cutCoeff u v A e * z else 0) =
      (if u e = x then cutCoeff u v A e * z else 0) +
      (if v e = x then cutCoeff u v A e * z else 0) := by
    intro x
    have hn := hne e
    by_cases hu : u e = x <;> by_cases hv : v e = x <;> simp_all
  simp_rw [hs]
  by_cases hu : u e ∈ A <;> by_cases hv : v e ∈ A <;>
    simp [Finset.sum_add_distrib, cutCoeff, hu, hv, eq_comm]

theorem pauplin_side_mass {E : Type*} [Fintype E] (u v : E → X)
    (hne : ∀ e, u e ≠ v e) (A : Finset X) (t : E → ℝ) :
    mass A (pauplinRow u v A t) = cutValue u v A t / 2 := by
  unfold mass pauplinRow
  rw [← Finset.sum_div, Finset.sum_comm]
  simp_rw [incident_cut_side u v hne A]
  rfl

theorem pauplin_complete {E : Type*} [Fintype E] (u v : E → X)
    (hne : ∀ e, u e ≠ v e) (A : Finset X) (t : E → ℝ)
    (ht : cutValue u v A t = 1) : Complete (pauplinRow u v A t) := by
  have ha := pauplin_side_mass u v hne A t
  have hb := pauplin_side_mass u v hne Aᶜ t
  rw [pauplinRow_compl, cutValue_compl, ht] at hb
  rw [ht] at ha
  have hs := mass_add_compl A (pauplinRow u v A t)
  unfold Complete
  linarith

/-- The literal nested source formula factors through the inverse's row sums. -/
theorem source_factor {S E : Type*} [Fintype S] [Fintype E]
    (u v : E → X) (A : S → Finset X) (R : Matrix E S ℝ) (s : S) :
    sourcePauplin u v A R s = pauplinRow u v (A s) (fun e => ∑ j, R e j) := by
  funext x
  unfold sourcePauplin pauplinRow
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  by_cases hi : u e = x ∨ v e = x
  · simp [hi, cutMatrix, Finset.mul_sum]
  · simp [hi]

theorem right_inverse_cut_constraint {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    (u v : E → X) (A : S → Finset X) (R : Matrix E S ℝ)
    (hR : cutMatrix u v A * R = 1) (s : S) :
    cutValue u v (A s) (fun e => ∑ j, R e j) = 1 := by
  have h := congrArg (fun N : Matrix S S ℝ => N *ᵥ (fun _ => (1 : ℝ))) hR
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec] at h
  have hs := congrFun h s
  simpa [Matrix.mulVec, dotProduct, cutValue, cutMatrix] using hs

/-- Every generalized Pauplin row, circular or otherwise and even when signed, lies in
the exact range of the source's half-lift. -/
theorem source_half_mass {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    (u v : E → X) (hne : ∀ e, u e ≠ v e) (A : S → Finset X)
    (R : Matrix E S ℝ) (hR : cutMatrix u v A * R = 1) (s : S) :
    Complete (sourcePauplin u v A R s) ∧ mass (A s) (sourcePauplin u v A R s) = 1/2 := by
  rw [source_factor]
  have ht := right_inverse_cut_constraint u v A R hR s
  exact ⟨pauplin_complete u v hne (A s) _ ht, by rw [pauplin_side_mass u v hne, ht]⟩

theorem source_reverse_formula {S E : Type*} [Fintype S] [Fintype E] [DecidableEq S]
    (u v : E → X) (hne : ∀ e, u e ≠ v e) (A : S → Finset X)
    (R : Matrix E S ℝ) (hR : cutMatrix u v A * R = 1) (s : S) (x : X) :
    reverseRow (A s) (sourcePauplin u v A R s) x =
      if x ∈ A s then 2 * sourcePauplin u v A R s x else 0 := by
  exact half_inverse_formula (A s) _ (source_half_mass u v hne A R hR s).2 x

end
end ReverseIndices
