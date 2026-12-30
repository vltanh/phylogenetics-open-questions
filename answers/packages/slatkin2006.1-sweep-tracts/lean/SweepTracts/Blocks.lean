module

public import SweepTracts.GrowthDefs

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped BigOperators
open MeasureTheory

namespace SweepTracts

variable (B m : ℕ) (t r u a : ℝ) (f x z : ℕ → ℝ)
variable (ht : 0 ≤ t) (ht' : t ≤ 1) (hu : 0 ≤ u) (ha : 0 ≤ a)
variable (hF : classFlow B t r a f x z) (hR : regularFrequency B m r u f)

include ht ht' hu hF in
private theorem recent_tag (j l : ℕ) (hl : j+l ≤ B)
    (hf : ∀ i, j ≤ i → i ≤ j+l → f i ≤ u) : x (j+l) ≤ t^l + u := by
  induction l with
  | zero => simpa using (hF.2.2.1 j hl).2.trans (le_add_of_nonneg_right hu)
  | succ l ih =>
    have hx := ih (by omega) (fun i hi hi' => hf i hi (by omega))
    rw [Nat.add_succ,pow_succ]
    obtain ⟨h₁,h₂,_⟩ := hF.2.2.2 (j+l) (by omega)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hx ht,
      mul_le_mul_of_nonneg_left (hf (j+l+1) (by omega) (by omega)) (sub_nonneg.mpr ht')]

include ht ht' hu hF in
private theorem mass_drop (j l : ℕ) (hl : j+l ≤ B)
    (hf : ∀ i, j ≤ i → i ≤ j+l → f i ≤ u) :
    x (j+l) + z (j+l) ≤ x j + z j + l*u := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hx := ih (by omega) (fun i hi hi' => hf i hi (by omega))
    rw [Nat.add_succ,Nat.cast_succ]
    have h := (hF.2.2.2 (j+l) (by omega)).2.1
    linarith only [hx,h,mul_le_mul_of_nonneg_left ht' (hF.2.2.1 (j+l) (by omega)).1,
      mul_le_mul_of_nonneg_left (hf (j+l+1) (by omega) (by omega)) (sub_nonneg.mpr ht'),
      mul_nonneg ht hu]

include ht ht' hu hF hR in
private theorem rare_loss (b l : ℕ) (hl : l ≤ m) (hB : b*m+l ≤ B) (hf : f (b*m+l) ≤ r) :
    z (b*m+l) ≤ z (b*m) + t^m + ((m:ℝ)+1)*u := by
  have h₁ : x (b*m) ≤ t^m + u := by
    cases b with
    | zero =>
      rw [zero_mul]
      have h := hR _ hB hf 0 (by omega) (by rw [zero_mul];omega)
      exact hF.2.1.trans (h.trans (le_add_of_nonneg_left (pow_nonneg ht _)))
    | succ b =>
      rw [Nat.succ_mul]
      exact recent_tag B t r u a f x z ht ht' hu hF _ _ (by rw [Nat.succ_mul] at hB;omega)
        (fun i hi hi' => hR _ hB hf i (by rw [Nat.succ_mul]; omega)
          (by rw [Nat.succ_mul]; omega))
  have h₂ := mass_drop B t r u a f x z ht ht' hu hF _ _ hB
    (fun i hi hi' => hR _ hB hf i hi' (by omega))
  linarith only [h₁,h₂,(hF.2.2.1 _ hB).1, mul_le_mul_of_nonneg_right
    (show (l:ℝ) ≤ m by exact_mod_cast hl) hu]

include ht ht' hu ha hF hR in
/-- `lem:blocks` First mergers within a block under frequency regularity. -/
theorem block_loss (b l : ℕ) (hl : l ≤ m) (hB : b*m+l ≤ B) :
    z (b*m+l) ≤ z (b*m) + blockCost m t u a := by
  have h (i : ℕ) (hi : i ≤ l) :
      z (b*m+i) ≤ z (b*m) + t^m + ((m:ℝ)+1)*u + i*a := by
    induction i with
    | zero =>
      simp only [Nat.cast_zero,zero_mul,add_zero]
      exact le_trans (le_add_of_nonneg_right (by positivity))
        (le_add_of_nonneg_right (by positivity))
    | succ i ih =>
      by_cases he : f (b*m+(i+1)) ≤ r
      · exact le_trans (rare_loss B m t r u a f x z ht ht' hu hF hR _ _ (by omega)
          (by omega) he) (le_add_of_nonneg_right (by positivity))
      · rw [Nat.add_succ,Nat.cast_succ]
        linarith only [ih (by omega),(hF.2.2.2 (b*m+i) (by omega)).2.2 (lt_of_not_ge he)]
  unfold blockCost
  linarith only [h l le_rfl,mul_le_mul_of_nonneg_right (show (l:ℝ) ≤ m by exact_mod_cast hl) ha]

include ht ht' hu ha hF hR in
/-- `lem:blocks` Cumulative merger bound over a block partition. -/
theorem total_loss (k : ℕ) (hk : B ≤ k*m) : z B ≤ k * blockCost m t u a := by
  have h (b j : ℕ) (hj : j ≤ B) (h' : j ≤ b*m) :
      z j ≤ b * blockCost m t u a := by
    induction b generalizing j with
    | zero =>
      rw [zero_mul] at h'
      simp [show j = 0 by omega,hF.1]
    | succ b ih =>
      rw [Nat.succ_mul] at h'
      rw [Nat.cast_succ,add_mul,one_mul]
      by_cases hh : j ≤ b*m
      · exact le_trans (ih j hj hh) (le_add_of_nonneg_right (by unfold blockCost; positivity))
      have hb := block_loss B m t r u a f x z ht ht' hu ha hF hR b (j-b*m)
        (by omega) (by omega)
      rw [Nat.add_sub_of_le (le_of_not_ge hh)] at hb
      exact hb.trans (add_le_add_left (ih _ (by omega) le_rfl) _)
  exact h k B le_rfl hk

end SweepTracts
