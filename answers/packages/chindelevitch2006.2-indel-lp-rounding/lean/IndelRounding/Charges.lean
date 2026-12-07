module
public import IndelRounding.Main

public section

namespace IndelRounding

open scoped ENNReal

theorem mismatch_upper_cost (P : Instance) (B : Extension P) :
    extensionCost P B ≤ mismatchUpperCost P B := by
  unfold extensionCost mismatchUpperCost
  apply Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun i _ => ?_
  by_cases hi : RealSite i
  · by_cases hm : mismatch d (B e.1 i) (B e.2 i)
    · simp only [hi, hm, and_self, ↓reduceIte, add_le_add_iff_left]
      split
      · rfl
      · exact P.opening_nonneg e d
    · have hns : ¬Starts P B e d i := fun h => hm h.1
      simp [hi, hm, hns]
  · simp [hi]

theorem shared_threshold_mismatch_mass (x y : ℝ) :
    (MeasureTheory.volume {t : ℝ | x < t ∧ t ≤ y}).toReal = max (y-x) 0 := by
  rw [show {t : ℝ | x < t ∧ t ≤ y} = Set.Ioc x y from rfl, Real.volume_Ioc, ENNReal.toReal_ofReal']

theorem real_site_card (L : ℕ) :
    ((Finset.univ : Finset (Site L)).filter RealSite).card = L := by
  have hh : (Finset.univ : Finset (Fin L)).card =
      ((Finset.univ : Finset (Site L)).filter RealSite).card := by
    refine Finset.card_bij (fun (i : Fin L) _ => (⟨i.val+1, by omega⟩ : Site L)) ?_ ?_ ?_
    · intro i _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change 0 < i.val + 1 ∧ i.val + 1 ≤ L
        exact ⟨by omega, i.isLt⟩⟩
    · intro i _ j _ eq
      apply Fin.ext
      have h := congrArg Fin.val eq
      change i.val + 1 = j.val + 1 at h
      omega
    · intro i hi
      have h := (Finset.mem_filter.mp hi).2
      refine ⟨⟨i.val - 1, by obtain ⟨_, _⟩ := h; omega⟩, Finset.mem_univ _, ?_⟩
      exact Fin.ext (by change i.val - 1 + 1 = i.val; have := h.1; omega)
  simpa using hh.symm

theorem asymmetric_affine_charge (P : Instance) (hL : 0 < P.width)
    (Q : Fractional P) (hQ : Q.Corrected) :
    fractionalMismatchCharge Q ≤ (P.width : ℝ) * Q.objective := by
  unfold fractionalMismatchCharge Fractional.objective
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro e he
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d _
  let s := (Finset.univ : Finset (Site P.width)).filter RealSite
  have bound (i : Site P.width) (hi : i ∈ s) : Q.u e d i ≤ ∑ j ∈ s, Q.w e d j := by
    have hi' := (Finset.mem_filter.mp hi).2
    have step (j : Site P.width) (hj : 0 < j.val) : Q.v e d j ≤ Q.v e d (previous j) + Q.w e d j := by
      have h := (hQ.2 e he d j hj).2.2.2.2.2.2
      linarith
    have hzero : Q.v e d 0 = 0 := (hQ.1.2.2.2.2 e he d 0).2.2.2.2.2.1 rfl
    have hx := opening_telescope (Q.v e d) (Q.w e d) step 0 i (Fin.zero_le _)
    rw [hzero, zero_add] at hx
    refine (le_trans (hQ.2 e he d i hi'.1).1 hx).trans ?_
    change (∑ j ∈ (Finset.univ.filter fun j : Site P.width => 0 < j.val ∧ j.val ≤ i.val), Q.w e d j) ≤ _
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      obtain ⟨_, hj⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.1, hj.2.trans hi'.2⟩
    · intro j _ _
      exact (hQ.1.2.2.2.2 e he d j).2.2.2.1
  simp only [← Finset.sum_filter, ← show s = Finset.univ.filter RealSite from rfl]
  let U := ∑ i ∈ s, P.slope e d * Q.u e d i
  let W := ∑ i ∈ s, P.opening e d * Q.w e d i
  have hu : 0 ≤ U := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (P.slope_nonneg e d) ((hQ.1.2.2.2.2 e he d i).1)
  have hz : (1 : ℝ) ≤ (P.width : ℝ) := by exact_mod_cast hL
  have hb :
      ∑ i ∈ s, P.opening e d * Q.u e d i ≤ (P.width : ℝ) * W := by
    calc
      _ ≤ ∑ _ ∈ s, W := by
        apply Finset.sum_le_sum
        intro i hi
        dsimp only [W]
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (bound i hi) (P.opening_nonneg e d)
      _ = _ := by simp [s, real_site_card]
  simp only [add_mul, Finset.sum_add_distrib]
  change U + _ ≤ (P.width : ℝ) * (U + W)
  rw [mul_add]
  exact add_le_add (le_mul_of_one_le_left hu hz) hb

theorem symmetric_interval_prices (a b m : ℝ) (hm : 0 ≤ m) :
    (a * Real.sqrt m ≤ b → 2*b + m*a ≤ (2 + Real.sqrt m)*b) ∧
      (b < a * Real.sqrt m → a+b ≤ (1 + Real.sqrt m)*a) := by
  constructor
  · intro h
    have hp := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg m)
    calc
      2*b + m*a = 2*b + (a * Real.sqrt m) * Real.sqrt m := by
        have hsq := Real.sq_sqrt hm
        linear_combination -a * hsq
      _ ≤ 2*b + b * Real.sqrt m := by gcongr
      _ = _ := by ring
  · intro h
    linarith only [h, show (1+Real.sqrt m)*a = a + a*Real.sqrt m by ring]

theorem star_opening_lower (p q r I D₁ D₂ D₃ : ℝ)
    (hI : 3-p-q-r ≤ I) (hD : 1 ≤ D₁) (hpr : p+r ≤ D₁) (hqr : q+r ≤ D₁)
    (hp : p ≤ D₂) (hr₂ : r ≤ D₂) (hq : q ≤ D₃) (hr₃ : r ≤ D₃) :
    7 / 2 ≤ I + D₁ + D₂ + D₃ := by
  by_cases hr : r ≤ 1/2
  · linarith
  by_cases h'p : 1/2 ≤ p
  · linarith
  by_cases h'q : 1/2 ≤ q
  · linarith
  · linarith

end IndelRounding
