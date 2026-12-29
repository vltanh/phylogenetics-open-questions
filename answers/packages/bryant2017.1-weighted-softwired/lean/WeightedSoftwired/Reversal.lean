module

public import WeightedSoftwired.TreeDefs
public import WeightedSoftwired.Example

@[expose] public section

namespace WeightedSoftwired

theorem alphabet_invariance {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (code : Bool → A) (hi : Function.Injective code) (b : Bool) (χ : Fin 4 → Bool) :
    codedScore code b χ = reducedParsimony b χ := by
  let decode := Function.invFun code
  have hd (x : Bool) : decode (code x) = x := Function.leftInverse_invFun hi x
  unfold codedScore reducedParsimony natMin
  apply le_antisymm
  · apply Finset.le_inf'
    intro x _
    apply (Finset.inf'_le _ (Finset.mem_univ (code ∘ x))).trans
    have he (v : Fin 7) :
        codedExtension code χ (code ∘ x) v = code (reducedExtension χ x v) := by
      unfold codedExtension reducedExtension
      split <;> rfl
    simp only [codedChanges,changes,he,hi.eq_iff,le_refl]
  · apply Finset.le_inf'
    intro x _
    apply (Finset.inf'_le _ (Finset.mem_univ (decode ∘ x))).trans
    have he (v : Fin 7) :
        reducedExtension χ (decode ∘ x) v = decode (codedExtension code χ x v) := by
      unfold codedExtension reducedExtension
      split <;> simp [hd]
    apply Finset.sum_le_sum
    intro e _
    simp only [he]
    by_cases hx : codedExtension code χ x e.1 = codedExtension code χ x e.2
    · simp [hx]
    · rw [ite_eq_right hx]
      split <;> decide

theorem coded_table {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    (code : Bool → A) (hi : Function.Injective code) :
    codedScore code false chi = 1 ∧ codedScore code true chi = 2 ∧
    codedScore code false psi = 2 ∧ codedScore code true psi = 1 := by
  simpa only [alphabet_invariance code hi,← example_parsimony_reduction] using
    example_score_table

theorem paired_ratio {r u v : ℝ} (hr : 1 < r) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    r^5 * pairedProfile r u v = max (max (u^2) (v^2)) (r*u*v) := by
  have hr0 := zero_lt_one.trans hr
  have h0 : 0 ≤ atom r u 1 := by unfold atom; positivity
  have h1 : 0 ≤ atom r v 2 := by unfold atom; positivity
  have h2 : 0 ≤ atom r u 2 := by unfold atom; positivity
  rw [pairedProfile, max_mul_of_nonneg _ _ (h2.trans (le_max_left _ _)),
    mul_max_of_nonneg _ _ h0, mul_max_of_nonneg _ _ h1,
    mul_max_of_nonneg _ _ (pow_nonneg hr0.le _),
    mul_max_of_nonneg _ _ (pow_nonneg hr0.le _),
    mul_max_of_nonneg _ _ (pow_nonneg hr0.le _)]
  have h₀ : r^5 * (atom r u 1 * atom r u 2) = u^2 := by
    unfold atom
    field_simp
    ring
  have h₁ : r^5 * (atom r u 1 * atom r v 1) = r*u*v := by
    unfold atom
    field_simp
    ring
  have h₂ : r^5 * (atom r v 2 * atom r u 2) = u*v/r := by
    unfold atom
    field_simp
    ring
  have h₃ : r^5 * (atom r v 2 * atom r v 1) = v^2 := by
    unfold atom
    field_simp
    ring
  have hc : u*v/r ≤ r*u*v := by
    rw [div_le_iff₀ hr0]
    nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hr.le (n:=2)) (mul_nonneg hu hv)]
  rw [h₀,h₁,h₂,h₃,max_assoc,max_assoc,max_left_comm (r*u*v),← max_assoc (u*v/r),
      max_eq_right hc,max_comm (r*u*v),← max_assoc]

theorem paired_comparison {r u v : ℝ} (hr : 1 < r) (hu : 0 < u) (hv : 0 < v)
    (hw : u+v=1) :
    (pairedProfile r u v < 1 / r^5 ↔ r*u*v < 1) ∧
    (pairedProfile r u v = 1 / r^5 ↔ r*u*v = 1) ∧
    (1 / r^5 < pairedProfile r u v ↔ 1 < r*u*v) := by
  have h := pow_pos (zero_lt_one.trans hr) 5
  have hm : max (u^2) (v^2) < 1 := by
    rw [max_lt_iff]
    constructor <;> nlinarith [mul_pos hu hv]
  have h₁ : pairedProfile r u v < 1 / r^5 ↔ r*u*v < 1 := by
    rw [lt_div_iff₀ h,mul_comm,paired_ratio hr hu.le hv.le,max_lt_iff]
    exact and_iff_right hm
  have h₂ : 1 / r^5 < pairedProfile r u v ↔ 1 < r*u*v := by
    rw [div_lt_iff₀ h,mul_comm,paired_ratio hr hu.le hv.le,lt_max_iff]
    exact or_iff_right (not_lt_of_ge hm.le)
  refine ⟨h₁,?_,h₂⟩
  exact ⟨fun he => le_antisymm (le_of_not_gt fun h => (h₂.mpr h).ne he.symm)
    (le_of_not_gt fun h => (h₁.mpr h).ne he),
    fun he => le_antisymm (le_of_not_gt fun h => (h₂.mp h).ne he.symm)
      (le_of_not_gt fun h => (h₁.mp h).ne he)⟩

theorem binary_reversal {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : u+v=1) :
    pairedProfile 2 u v < 1/32 := by
  have hc : 2*u*v < 1 := by nlinarith [sq_nonneg (u-v)]
  convert (paired_comparison (r := 2) (by norm_num) hu hv hw).1.mpr hc using 1
  norm_num

end WeightedSoftwired
