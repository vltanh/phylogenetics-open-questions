module
public import DuplicateQuotient.Defs
public import DuplicateQuotient.Charts
@[expose] public section
open scoped BigOperators
open MeasureTheory
namespace DuplicateQuotient

theorem product_minus_bound {E : Type*} [DecidableEq E] (s : Finset E) (r : E → ℝ)
    (hr : ∀ e ∈ s, 0 ≤ r e ∧ r e ≤ 1) :
    1 - ∑ e ∈ s, r e ≤ ∏ e ∈ s, (1 - r e) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
      have hre := hr e (Finset.mem_insert_self _ _)
      have hrs : ∀ j ∈ s, 0 ≤ r j ∧ r j ≤ 1 :=
        fun j hj => hr j (Finset.mem_insert_of_mem hj)
      have hsum : 0 ≤ ∑ j ∈ s, r j := Finset.sum_nonneg (fun j hj => (hrs j hj).1)
      have hi := ih hrs
      have hm := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hre.2)
      have hp := mul_nonneg hre.1 hsum
      rw [Finset.sum_insert he, Finset.prod_insert he]
      nlinarith

theorem product_plus_aux {E : Type*} [DecidableEq E] (s : Finset E) (r : E → ℝ)
    (hr : ∀ e ∈ s, 0 ≤ r e) :
    (∏ e ∈ s, (1 + r e)) * (1 - ∑ e ∈ s, r e) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
      have hre := hr e (Finset.mem_insert_self _ _)
      have hrs : ∀ j ∈ s, 0 ≤ r j := fun j hj => hr j (Finset.mem_insert_of_mem hj)
      have hsum : 0 ≤ ∑ j ∈ s, r j := Finset.sum_nonneg hrs
      have hp : 0 ≤ ∏ j ∈ s, (1 + r j) :=
        Finset.prod_nonneg (fun j hj => by linarith [hrs j hj])
      have hi := ih hrs
      have hterm := mul_nonneg (mul_nonneg hp hre) (add_nonneg hre hsum)
      rw [Finset.sum_insert he, Finset.prod_insert he]
      nlinarith

theorem product_budget_bounds {E : Type*} [Fintype E] (r : E → ℝ)
    (hr : ∀ e, 0 ≤ r e) (hb : (∑ e, r e) ≤ 1 / 8)
    (signs : E → Bool) :
    (7 : ℝ) / 8 ≤ ∏ e, signedFactor (r e) (signs e) ∧
      (∏ e, signedFactor (r e) (signs e)) ≤ (8 : ℝ) / 7 := by
  classical
  have hsmall : ∀ e, r e ≤ 1 := by
    intro e
    have he := Finset.single_le_sum (fun j _ => hr j) (Finset.mem_univ e)
    linarith
  have lower := product_minus_bound Finset.univ r (fun e _ => ⟨hr e, hsmall e⟩)
  have upper := product_plus_aux Finset.univ r (fun e _ => hr e)
  have hprodnonneg : 0 ≤ ∏ e, (1 + r e) :=
    Finset.prod_nonneg (fun e _ => by linarith [hr e])
  have hcross := mul_nonneg hprodnonneg (sub_nonneg.mpr hb)
  have hminus : (∏ e, (1 - r e)) ≤ ∏ e, signedFactor (r e) (signs e) := by
    apply Finset.prod_le_prod₀
    · intro e _
      linarith [hsmall e]
    · intro e _
      cases signs e <;> simp [signedFactor] <;> linarith [hr e]
  have hplus : (∏ e, signedFactor (r e) (signs e)) ≤ ∏ e, (1 + r e) := by
    apply Finset.prod_le_prod₀
    · intro e _
      cases signs e <;> simp [signedFactor] <;> linarith [hr e, hsmall e]
    · intro e _
      cases signs e <;> simp [signedFactor] <;> linarith [hr e]
  constructor <;> nlinarith

theorem mean_bounds {I : Type*} [Fintype I] [Nonempty I] (f : I → ℝ) (L U : ℝ)
    (hf : ∀ i, L ≤ f i ∧ f i ≤ U) : L ≤ mean f ∧ mean f ≤ U := by
  classical
  have hn : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hl := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hf i).1)
  have hu := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hf i).2)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hl hu
  constructor
  · exact (le_div_iff₀ hn).2 (by simpa [mul_comm] using hl)
  · exact (div_le_iff₀ hn).2 (by simpa [mul_comm] using hu)

/-- This bounds the actual CFN spin-sum polynomial for every incidence/sign table. -/
theorem site_factor_bounds {I E : Type*} [Fintype I] [Nonempty I] [Fintype E]
    (r : E → ℝ) (hr : ∀ e, 0 ≤ r e) (hb : (∑ e, r e) ≤ 1 / 8)
    (s : I → E → Bool) : (7 : ℝ) / 8 ≤ siteFactor r s ∧ siteFactor r s ≤ (8 : ℝ) / 7 :=
  mean_bounds _ _ _ (fun i => product_budget_bounds r hr hb (s i))

theorem two_site_factor_bounds {I E : Type*} [Fintype I] [Nonempty I] [Fintype E]
    (r : E → ℝ) (hr : ∀ e, 0 ≤ r e) (hb : (∑ e, r e) ≤ 1 / 8)
    (s t : I → E → Bool) :
    (49 : ℝ) / 64 ≤ twoSiteFactor r s t ∧ twoSiteFactor r s t ≤ (64 : ℝ) / 49 := by
  have hs := site_factor_bounds r hr hb s
  have ht := site_factor_bounds r hr hb t
  have hl := mul_le_mul hs.1 ht.1 (by norm_num : (0 : ℝ) ≤ 7 / 8)
    (show 0 ≤ siteFactor r s by linarith)
  have hu := mul_le_mul hs.2 ht.2 (show 0 ≤ siteFactor r t by linarith)
    (by norm_num : (0 : ℝ) ≤ 8 / 7)
  norm_num at hl hu
  exact ⟨hl, hu⟩

theorem uniform_fidelity_budget {E : Type*} [Fintype E] [Nonempty E]
    (r : E → ℝ) (h : ∀ e, r e ≤ 1 / (8 * Fintype.card E)) :
    (∑ e, r e) ≤ 1 / 8 := by
  classical
  have hn : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  calc
    _ ≤ ∑ _e : E, (1 : ℝ) / (8 * Fintype.card E) := Finset.sum_le_sum (fun e _ => h e)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hn] <;> ring

/-- Integrating out continuous branch lengths preserves the same uniform bounds. -/
theorem scaled_evidence_bounds {X I E : Type*} [MeasurableSpace X]
    [Fintype I] [Nonempty I] [Fintype E] (μ : Measure X) [IsProbabilityMeasure μ]
    (r : X → E → ℝ) (s t : I → E → Bool)
    (hr : ∀ᵐ x ∂μ, ∀ e, 0 ≤ r x e)
    (hb : ∀ᵐ x ∂μ, (∑ e, r x e) ≤ 1 / 8)
    (hi : Integrable (fun x => twoSiteFactor (r x) s t) μ) :
    2401 ≤ 3136 * (∫ x, twoSiteFactor (r x) s t ∂μ) ∧
      3136 * (∫ x, twoSiteFactor (r x) s t ∂μ) ≤ 4096 := by
  have hlo : ∀ᵐ x ∂μ, (49 : ℝ) / 64 ≤ twoSiteFactor (r x) s t := by
    filter_upwards [hr, hb] with x hx hbx
    exact (two_site_factor_bounds (r x) hx hbx s t).1
  have hup : ∀ᵐ x ∂μ, twoSiteFactor (r x) s t ≤ (64 : ℝ) / 49 := by
    filter_upwards [hr, hb] with x hx hbx
    exact (two_site_factor_bounds (r x) hx hbx s t).2
  have h := evidence_bounds μ _ hi (49 / 64) (64 / 49) hlo hup
  constructor <;> nlinarith [h.1, h.2]

theorem posterior_mass_bound (m : ℕ) (hm : 2 ≤ m) (N a b : ℝ) (hN : 0 < N)
    (hal : 2401 * N ≤ a) (hau : a ≤ 4096 * N)
    (hbl : 2401 * N * (2 * (m : ℝ) - 2) ≤ b) :
    a / (a + b) ≤ deletionBound m := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hd : 0 ≤ 2 * (m : ℝ) - 2 := by linarith
  have ha : 0 < a := by nlinarith
  have hb : 0 ≤ b := by nlinarith [mul_nonneg (le_of_lt hN) hd]
  have hp : 0 < 4096 + 2401 * (2 * (m : ℝ) - 2) := by linarith
  unfold deletionBound
  apply (div_le_div_iff₀ (by linarith : 0 < a + b) hp).2
  have h1 := mul_le_mul_of_nonneg_right hau (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2401) hd)
  have h2 := mul_le_mul_of_nonneg_left hbl (by norm_num : (0 : ℝ) ≤ 4096)
  nlinarith

theorem deletion_bound_strict (m : ℕ) (hm : 2 ≤ m) : deletionBound m < 1 / (m : ℝ) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  unfold deletionBound
  apply (div_lt_div_iff₀ (by nlinarith : 0 < 4096 + 2401 * (2 * (m : ℝ) - 2))
    (by linarith : 0 < (m : ℝ))).2
  nlinarith

/-- The insertion-coordinate form of the all-size obstruction: exactly one
    attachment preserves the duplicate clade; all 2m-2 others destroy it. -/
theorem insertion_posterior_bound {R : Type*} [Fintype R] [Nonempty R]
    (m : ℕ) (hm : 2 ≤ m) (good : R → ℝ) (bad : R → Fin (2 * m - 2) → ℝ)
    (hg : ∀ r, 2401 ≤ good r ∧ good r ≤ 4096)
    (hb : ∀ r j, 2401 ≤ bad r j) :
    (∑ r, good r) / ((∑ r, good r) + ∑ r, ∑ j, bad r j) ≤ deletionBound m := by
  classical
  have hN : (0 : ℝ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  have hal := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => (hg r).1)
  have hau := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) => (hg r).2)
  have hbl := Finset.sum_le_sum (fun r (_ : r ∈ Finset.univ) =>
    Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hb r j))
  have hc : ((2 * m - 2 : ℕ) : ℝ) = 2 * (m : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin] at hal hau hbl
  apply posterior_mass_bound m hm (Fintype.card R) _ _ hN
  · simpa [mul_comm] using hal
  · simpa [mul_comm] using hau
  · rw [hc] at hbl
    simpa [mul_comm, mul_left_comm, mul_assoc] using hbl

/-- Any re-expansion supported on the duplicate-clade event has this event gap. -/
theorem deletion_tv_event_bound (m : ℕ) (hm : 2 ≤ m) (posteriorEvent : ℝ)
    (hp : posteriorEvent ≤ deletionBound m) :
    1 - 1 / (m : ℝ) < 1 - posteriorEvent := by
  have h := deletion_bound_strict m hm
  linarith

end DuplicateQuotient
