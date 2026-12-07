module

public import RareTransfer.Margins

public section

open scoped BigOperators Classical

namespace RareTransfer

private theorem siteMass_condition_internal (t : Split) (p : Edges) (x : Site) :
    siteMass t p x =
      (∑ root : Bool, ∑ middle : Bool,
        (if middle then p 4 else 1 - p 4) *
          ∏ i : Fin 4, if (root.xor (rightSide t i && middle)).xor (x i)
            then p i.castSucc else 1 - p i.castSucc) / 2 := by
  classical
  have h4 : (4 : Fin 5) = Fin.last 4 := by decide
  unfold siteMass
  congr 1
  apply Finset.sum_congr rfl
  intro root _
  let join : Bool × (Fin 4 → Bool) ≃ (Fin 5 → Bool) := Fin.snocEquiv (fun _ => Bool)
  rw [← Fintype.sum_equiv join _ _ (fun _ => rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro middle _
  let required (i : Fin 4) := (root.xor (rightSide t i && middle)).xor (x i)
  have aligned (f : Fin 4 → Bool) : emittedSite t root
      (Fin.snoc (α := fun _ => Bool) f middle) = x ↔ f = required := by
    rw [funext_iff, funext_iff]
    apply forall_congr'
    intro i
    simp only [emittedSite, h4, Fin.snoc_last, Fin.snoc_castSucc, required]
    cases root <;> cases rightSide t i <;> cases middle <;> cases f i <;> cases x i <;> decide
  have weights (f : Fin 4 → Bool) :
      (∏ e : Fin 5, if Fin.snoc (α := fun _ => Bool) f middle e then p e else 1 - p e) =
        (if middle then p 4 else 1 - p 4) * ∏ i : Fin 4,
          if f i then p i.castSucc else 1 - p i.castSucc := by
    rw [Fin.prod_univ_castSucc, h4]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact mul_comm _ _
  change (∑ f : Fin 4 → Bool,
      if emittedSite t root (Fin.snoc (α := fun _ => Bool) f middle) = x then
        ∏ e : Fin 5, if Fin.snoc (α := fun _ => Bool) f middle e then p e else 1 - p e
      else 0) = _
  simp_rw [aligned, weights]
  rw [Finset.sum_eq_single required]
  · simp [required]
  · intro f _ hne
    simp [hne]
  · simp

/-- The two exact one-site probability gaps for the CFN quartet. -/
theorem one_site_probability_gaps (rho : ℝ) :
    splitProbability rho .ac_bd - splitProbability rho .ab_cd = oneSiteGap rho ∧
    splitProbability rho .ac_bd - splitProbability rho .ad_bc =
      (1 - 2 * rho^3) * (rho - rho^3)^2 := by
  constructor <;>
    simp only [splitProbability, siteMass_condition_internal, Fintype.sum_bool, Fin.prod_univ_succ] <;>
    simp [rightSide, branchRates, oneSiteGap] <;> ring

private theorem siteMass_law (t : Split) (p : Edges) (rates : EdgeRates p) :
    IsLaw (siteMass t p) := by
  classical
  let weight (f : Fin 5 → Bool) := ∏ e, if f e then p e else 1 - p e
  have norm : ∑ f, weight f = 1 := by
    have h := Finset.sum_prod_piFinset (Finset.univ : Finset Bool)
      (fun e : Fin 5 => fun x => if x then p e else 1 - p e)
    rw [Fintype.piFinset_univ] at h
    simpa [weight, Fintype.sum_bool] using h
  constructor
  · intro x
    unfold siteMass
    apply div_nonneg _ (by norm_num)
    apply Finset.sum_nonneg
    intro root _
    apply Finset.sum_nonneg
    intro f _
    split_ifs
    · exact Finset.prod_nonneg (fun e _ => by
        split_ifs <;> linarith [(rates e).1, (rates e).2])
    · exact le_rfl
  · unfold siteMass
    rw [← Finset.sum_div, Finset.sum_comm]
    have h (root : Bool) :
        (∑ x : Site, ∑ f : Fin 5 → Bool,
          if emittedSite t root f = x then weight f else 0) = 1 := by
      rw [Finset.sum_comm, ← norm]
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.sum_eq_single (emittedSite t root f)]
      · simp
      · intro x _ hx
        simp [Ne.symm hx]
      · simp
    change ((∑ root : Bool, ∑ x : Site, ∑ f : Fin 5 → Bool,
      if emittedSite t root f = x then weight f else 0) / 2) = 1
    simp only [h, Fintype.sum_bool]
    norm_num

private theorem baseline_one_law (rho : ℝ) (hr : 0 < rho) (hsmall : rho < 1 / 2) :
    IsLaw (baseline 1 rho) := by
  classical
  have rates : EdgeRates (branchRates rho) := by
    intro e
    unfold branchRates
    split_ifs
    · exact ⟨hr.le, hsmall.le⟩
    · refine ⟨by positivity, ?_⟩
      have hl : rho ^ 3 < (1 / 2 : ℝ)^3 := pow_lt_pow_left₀ hsmall hr.le (by decide)
      linarith
  have h := siteMass_law .ab_cd (branchRates rho) rates
  constructor
  · intro x
    simpa [baseline, locusMass] using h.1 (x 0)
  · let site : Alignment 1 ≃ Site := Equiv.funUnique (Fin 1) Site
    calc
      _ = ∑ x : Site, siteMass .ab_cd (branchRates rho) x := by
        apply Fintype.sum_equiv site
        intro x
        simp [baseline, locusMass, site, Equiv.funUnique]
      _ = 1 := h.2

private theorem filtered_score (t : Split) (x : Alignment 1) :
    score .filtered t x = (if x 0 = rightSide t ∨ x 0 = (fun i => !(rightSide t i))
      then 1 else 0) := by
  have he : Saturated t x ↔ x 0 = rightSide t ∨ x 0 = (fun i => !(rightSide t i)) := by
    constructor
    · exact fun h => h 0
    · intro h i
      simpa only [Fin.eq_zero i] using h
  simp [score, he]

private theorem filtered_expect (rho : ℝ) (t : Split) :
    expect (baseline 1 rho) (score .filtered t) = splitProbability rho t := by
  classical
  let site : Alignment 1 ≃ Site := Equiv.funUnique (Fin 1) Site
  let a := rightSide t
  let b : Site := fun j => !(rightSide t j)
  have hab : a ≠ b := by
    intro h
    have he := congrFun h 0
    cases t <;> simp [a, b, rightSide] at he
  let p := siteMass .ab_cd (branchRates rho)
  unfold expect
  calc
    _ = ∑ x : Site, p x * (if x = a ∨ x = b then 1 else 0) := by
      apply Fintype.sum_equiv site
      intro x
      simp [filtered_score, baseline, locusMass, site, Equiv.funUnique, a, b, p]
    _ = ∑ x : Site, ((if x = a then p x else 0) + (if x = b then p x else 0)) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases ha : x = a
      · subst x
        simp [hab]
      · by_cases hb : x = b <;> simp [ha, hb, hab.symm]
    _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_ite_eq', splitProbability, p, a, b]

private theorem filtered_adverse (t : Split) (ht : t ≠ wrong) :
    adverse (methodMargin (length := 1) .filtered t) = 1 := by
  let x : Alignment 1 := fun _ => rightSide t
  have sep : ∀ t : Split, t ≠ wrong →
      rightSide t ≠ rightSide wrong ∧ rightSide t ≠ fun i => !(rightSide wrong i) := by
    decide
  have one : -methodMargin .filtered t x = 1 := by
    rcases sep t ht with ⟨h₁, h₂⟩
    simp [methodMargin, filtered_score, x, h₁, h₂]
  apply IsGreatest.csSup_eq
  refine ⟨⟨x, one⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  simp only [methodMargin, filtered_score]
  split_ifs <;> norm_num

/-- The sharp one-site alignment-mixture radius for the filtered score. -/
theorem one_site_filtered_radius (rho : ℝ) (positiveRho : 0 < rho) (smallRho : rho < 1 / 2)
    (eta : ℝ) (etaLower : 0 ≤ eta) (etaUpper : eta ≤ 1) :
    (∀ q : Alignment 1 → ℝ, IsLaw q → ∀ t, t ≠ wrong →
      0 < expect (mixture eta (baseline 1 rho) q) (methodMargin .filtered t))
      ↔ eta < oneSiteGap rho / (1 + oneSiteGap rho) := by
  have hpos : 0 < oneSiteGap rho := by
    have hh : rho ^ 3 < (1 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ smallRho positiveRho.le (by decide)
    unfold oneSiteGap
    exact mul_pos (mul_pos (by linarith) (by positivity)) (by linarith [pow_nonneg positiveRho.le 4])
  have gap_eq (t : Split) : expect (baseline 1 rho) (methodMargin .filtered t) =
      splitProbability rho wrong - splitProbability rho t := by
    simp only [expect, methodMargin, mul_sub, Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) (filtered_expect rho wrong) (filtered_expect rho t)
  have gaps := one_site_probability_gaps rho
  have hcompare : oneSiteGap rho ≤ (1 - 2 * rho^3) * (rho - rho^3)^2 := by
    have hh : rho ^ 3 < (1 / 2 : ℝ) ^ 3 := pow_lt_pow_left₀ smallRho positiveRho.le (by decide)
    have hfactor : 0 ≤ (1 - 2*rho) * (1 - 2*rho^3) * rho^3 := by
      apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    have he : (1 - 2*rho^3) * (rho - rho^3)^2 - oneSiteGap rho =
        (1 - 2*rho) * (1 - 2*rho^3) * rho^3 := by
      unfold oneSiteGap
      ring
    linarith
  have hbound (t : Split) (ht : t ≠ wrong) :
      oneSiteGap rho ≤ expect (baseline 1 rho) (methodMargin .filtered t) := by
    rw [gap_eq]
    cases t
    · exact gaps.1.ge
    · exact (ht rfl).elim
    · exact gaps.2.symm ▸ hcompare
  rw [sharp_radius _ (baseline_one_law rho positiveRho smallRho) _ _
    (fun t ht => hpos.trans_le (hbound t ht)) (fun t ht => by rw [filtered_adverse t ht]; norm_num)
    eta etaLower etaUpper]
  constructor
  · intro h
    have hgap := h .ab_cd (by decide)
    rw [pairRadius, gap_eq, filtered_adverse _ (by decide), show wrong = Split.ac_bd from rfl, gaps.1,
      add_comm] at hgap
    exact hgap
  · intro h t ht
    have hv := hbound t ht
    have hp := hpos.trans_le hv
    rw [pairRadius, filtered_adverse t ht, lt_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at h
    nlinarith [mul_nonneg (sub_nonneg.mpr etaUpper) (sub_nonneg.mpr hv)]

end RareTransfer
