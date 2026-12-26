module
public import FastMulRFS.CounterexampleThinning
public import FastMulRFS.BirthDeath

@[expose] public section

namespace FastMulRFS.Counterexample
open scoped BigOperators

/-- Formal part of `lem:thinning`. -/
theorem parameter_defect_bound (C : ℝ) (hC : 10000 ≤ C) :
    defectProbability (birthParameter C) (leafSurvival C) (outgroupSurvival C) ≤ 16/C^7 := by
  have hCp : 0 < C := by linarith
  have hp := parameter_bounds C hC
  have hg : 0 ≤ outgroupSurvival C := by unfold outgroupSurvival; positivity
  have hg1 : outgroupSurvival C ≤ 1 := by
    unfold outgroupSurvival
    apply (div_le_one (by positivity : 0 < C^7)).mpr
    exact one_le_pow₀ (by linarith : 1 ≤ C)
  rw [← coupling_parameter_identity C hCp]
  exact defect_bound _ _ _ hp.1 (by linarith [hp.2.1]) hp.2.2.1.le
    (by linarith [hp.2.2.2.1]) hg hg1

/-- Formal part of `thm:countertransfer`. -/
theorem rival_witness_positive (C : ℝ) (hC : 10000 ≤ C) :
    0 < rivalWitnessLower C := by
  have hCp : 0 < C := by linarith
  have hp := parameter_bounds C hC
  have ha : 0 < birthParameter C := hp.1
  have hna : 0 < 1-birthParameter C := by linarith [hp.2.1]
  have hs : 0 < leafSurvival C := hp.2.2.1
  have hns : 0 < 1-leafSurvival C := by linarith [hp.2.2.2.1]
  have hg : 0 < outgroupSurvival C := by unfold outgroupSurvival; positivity
  unfold rivalWitnessLower
  rw [rival_complete_count,yule_six_counts.1]
  positivity

/-- Six singleton marks contribute 1/972, while the tail contributes at
worst minus one per family. This is the exact resulting algebra. -/
theorem six_tail_identity (t r : ℝ) :
    t*(1-r)*r^5/972-t*r^6 = idealLower t r := by
  unfold idealLower
  ring

theorem ideal_parameter_bound (C t r : ℝ) (hC : 10000 ≤ C)
    (ht : 4/C ≤ t) (hr : 2/C ≤ r) (hrhi : r ≤ 6/C) :
    128*(C-5838)/(972*C^7) ≤ idealLower t r := by
  have hCp : 0 < C := by linarith
  have ht0 : 0 ≤ 4/C := by positivity
  have hr0 : 0 ≤ 2/C := by positivity
  have hfac0 : 0 ≤ 1-5838/C := by
    have h := (div_le_one hCp).mpr (show (5838 : ℝ) ≤ C by linarith)
    linarith
  have hfac : 1-5838/C ≤ 1-973*r := by
    calc
      1-5838/C = 1-973*(6/C) := by ring
      _ ≤ 1-973*r := sub_le_sub_left (mul_le_mul_of_nonneg_left hrhi (by norm_num)) 1
  have hpow : (2/C)^5 ≤ r^5 := pow_le_pow_left₀ hr0 hr 5
  have hprod : (4/C)*(2/C)^5*(1-5838/C)/972 ≤ t*r^5*(1-973*r)/972 := by
    have hm1 := mul_le_mul ht hpow (pow_nonneg hr0 5) (ht0.trans ht)
    have hm2 := mul_le_mul hm1 hfac hfac0
      (mul_nonneg (ht0.trans ht) (pow_nonneg (hr0.trans hr) 5))
    exact div_le_div_of_nonneg_right hm2 (by norm_num)
  have he : (4/C)*(2/C)^5*(1-5838/C)/972 = 128*(C-5838)/(972*C^7) := by
    field_simp [hCp.ne']
    ring
  simpa only [he,idealLower] using hprod

/-- The explicit rates defeat the true tree by a strictly positive
expected RF score. e is the coupling-event probability; its 16/C^7 bound
comes from the fifteen species-pair events and the outgroup survival. Formal part of `thm:countertransfer`. -/
theorem counterexample_gap_bound (C t r e actual ideal : ℝ) (hC : 10000 ≤ C)
    (ht : 4/C ≤ t) (hr : 2/C ≤ r) (hrhi : r ≤ 6/C)
    (he : e ≤ 16/C^7) (hideal : idealLower t r ≤ ideal)
    (hcouple : ideal-2*e ≤ actual) :
    explicitGap C ≤ actual ∧ 0 < actual := by
  have hCp : 0 < C := by linarith
  have hlo := ideal_parameter_bound C t r hC ht hr hrhi
  have hid : 128*(C-5838)/(972*C^7)-2*(16/C^7) = explicitGap C := by
    unfold explicitGap
    field_simp [hCp.ne']
    ring
  have hg : explicitGap C ≤ actual := by rw [← hid]; linarith
  have hp : 0 < explicitGap C := by
    unfold explicitGap
    apply div_pos
    · linarith
    · positivity
  exact ⟨hg,lt_of_lt_of_le hp hg⟩

/-- Formal part of `thm:countertransfer`. -/
theorem explicit_10000_gap :
    explicitGap 10000 = (3919 : ℝ)/75937500000000000000000000000 ∧
    0 < explicitGap 10000 := by norm_num [explicitGap]

/-- The probability of an adverse family is bounded by four retained
singleton copies or a coupling defect. -/
theorem adverse_parameter_bound (C t r e q : ℝ) (hC : 10000 ≤ C)
    (ht0 : 0 ≤ t) (ht : t ≤ 6/C) (hr0 : 0 ≤ r) (hr : r ≤ 6/C)
    (he : e ≤ 16/C^7) (hq : q ≤ t*r^3+e) : q ≤ adverseUpper C := by
  have hCp : 0 < C := by linarith
  have hpow : r^3 ≤ (6/C)^3 := pow_le_pow_left₀ hr0 hr 3
  have hmul : t*r^3 ≤ (6/C)*(6/C)^3 :=
    (mul_le_mul_of_nonneg_left hpow ht0).trans (mul_le_mul_of_nonneg_right ht (by positivity))
  have hid : (6/C)*(6/C)^3+16/C^7 = adverseUpper C := by
    unfold adverseUpper
    field_simp [hCp.ne']
    ring
  rw [← hid]
  linarith

/-- Empty-family filtering leaves the score-sign counterexample intact,
and its conditional adversarial probability still tends to zero. Formal part of `thm:nothreshold`. -/
theorem retained_adverse_bound (C q accept : ℝ) (hC : 10000 ≤ C)
    (hq0 : 0 ≤ q) (hq : q ≤ adverseUpper C) (ha : 4/C ≤ accept) :
    q/accept ≤ retainedAdverseUpper C := by
  have hCp : 0 < C := by linarith
  have h4 : 0 < 4/C := by positivity
  have hap : 0 < accept := lt_of_lt_of_le h4 ha
  have hqhi : 0 ≤ adverseUpper C := hq0.trans hq
  calc
    q/accept ≤ adverseUpper C/(4/C) := div_le_div₀ hqhi hq h4 ha
    _ = retainedAdverseUpper C := by
      unfold adverseUpper retainedAdverseUpper
      field_simp [hCp.ne']
      ring

/-- Formal part of `thm:nothreshold`. -/
theorem retained_adverse_vanishes :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 10000 ≤ C ∧ retainedAdverseUpper C < ε := by
  intro ε hε
  let C : ℝ := 10000+329/ε
  have hCp : 0 < C := by dsimp [C]; positivity
  have hC : 10000 ≤ C := by
    have hh : 0 ≤ 329/ε := by positivity
    dsimp [C]
    linarith
  have hC1 : 1 ≤ C := by linarith
  have h3 : C ≤ C^3 := by simpa using pow_le_pow_right₀ hC1 (show 1 ≤ 3 by decide)
  have h6 : C ≤ C^6 := by simpa using pow_le_pow_right₀ hC1 (show 1 ≤ 6 by decide)
  have h3p : 0 < C^3 := by positivity
  have h6p : 0 < C^6 := by positivity
  have hterm3 : 324/C^3 ≤ 324/C :=
    (div_le_div_iff₀ h3p hCp).mpr (by nlinarith)
  have hterm6 : 4/C^6 ≤ 4/C :=
    (div_le_div_iff₀ h6p hCp).mpr (by nlinarith)
  have hCε : 328 < ε*C := by
    have hh : (329/ε)*ε = 329 := div_mul_cancel₀ _ hε.ne'
    dsimp [C]
    nlinarith
  refine ⟨C,hC,?_⟩
  unfold retainedAdverseUpper
  have hquot : 328/C < ε := (div_lt_iff₀ hCp).mpr hCε
  calc
    324/C^3+4/C^6 ≤ 324/C+4/C := add_le_add hterm3 hterm6
    _ = 328/C := by ring
    _ < ε := hquot

variable {Ω : Type*} [Fintype Ω]

/-- Coupled actual and ideal compressed observations may have different
taxon sets. The one-NNI bound handles that change without conditioning. Formal part of `thm:countertransfer`. -/
theorem coupling_score_bound (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (bad : Ω → Prop)
    (heq : ∀ x, ¬ bad x → actual x = ideal x) :
    (∑ x, μ.mass x*(scoreDifference (ideal x) : ℝ))-2*eventMass μ bad ≤
      ∑ x, μ.mass x*(scoreDifference (actual x) : ℝ) := by
  classical
  have hpoint : ∀ x, (scoreDifference (ideal x) : ℝ)-2*indicator (bad x) ≤
      (scoreDifference (actual x) : ℝ) := by
    intro x
    by_cases hb : bad x
    · have hi := score_difference_bounds (ideal x)
      have ha := score_difference_bounds (actual x)
      have hi' : (scoreDifference (ideal x) : ℝ) ≤ 1 := by exact_mod_cast hi.2
      have ha' : (-1 : ℝ) ≤ scoreDifference (actual x) := by exact_mod_cast ha.1
      simp only [indicator,ite_eq_left hb]
      linarith
    · simp [indicator,hb,heq x hb]
  have hs := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset Ω)) =>
    mul_le_mul_of_nonneg_left (hpoint x) (μ.nonneg x))
  simpa only [mul_sub,Finset.sum_sub_distrib,eventMass,
    show ∀ x, μ.mass x*(2*indicator (bad x)) = 2*(μ.mass x*indicator (bad x)) by
      intro x; ring,Finset.mul_sum] using hs

/-- Below four retained singleton copies there is no internal ideal split.
Any actual adversarial family is therefore covered by the four-copy tail
or the explicitly coupled defect event. Formal part of `thm:countertransfer`. -/
theorem adverse_event_cover (μ : FamilyLaw Ω)
    (actual ideal : Ω → Observation Split) (bad large : Ω → Prop)
    (heq : ∀ x, ¬ bad x → actual x = ideal x)
    (hsmall : ∀ x, ¬ large x → (ideal x).splits = ∅) :
    eventMass μ (fun x => ¬ Compatible trueSplits (actual x)) ≤
      eventMass μ large+eventMass μ bad := by
  classical
  have hp : ∀ x, indicator (¬ Compatible trueSplits (actual x)) ≤
      indicator (large x)+indicator (bad x) := by
    intro x
    by_cases hb : bad x
    · have hi := indicator_le_one (¬ Compatible trueSplits (actual x))
      have hn := indicator_nonneg (large x)
      rw [show indicator (bad x) = 1 by simp [indicator,hb]]
      linarith
    · by_cases hl : large x
      · simpa [indicator,hl,hb] using indicator_le_one (¬ Compatible trueSplits (actual x))
      · have hc : Compatible trueSplits (actual x) := by
          rw [heq x hb]
          simp [Compatible,hsmall x hl]
        simp [indicator,hb,hl,hc]
  have hs := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset Ω)) =>
    mul_le_mul_of_nonneg_left (hp x) (μ.nonneg x))
  simpa only [mul_add,Finset.sum_add_distrib,eventMass] using hs

/-- The count decomposition uses conditional score identities, not a
postulated positive-drift inequality. These identities are supplied by
exchangeability for partial families and the finite six-tip YHK count. Formal part of `thm:countertransfer`. -/
theorem ideal_score_assembly (μ : FamilyLaw Ω) (obs : Ω → Observation Split)
    (bucket : Ω → Fin 3) (t r : ℝ)
    (hpartial : (∑ x, μ.mass x*(if bucket x = 0 then
      (scoreDifference (obs x) : ℝ) else 0)) = 0)
    (hsix : (∑ x, μ.mass x*(if bucket x = 1 then
      (scoreDifference (obs x) : ℝ) else 0)) = t*(1-r)*r^5/972)
    (htail : eventMass μ (fun x => bucket x = 2) = t*r^6) :
    idealLower t r ≤ ∑ x, μ.mass x*(scoreDifference (obs x) : ℝ) := by
  classical
  have hpoint : ∀ x, -(indicator (bucket x = 2)) ≤
      (if bucket x = 2 then (scoreDifference (obs x) : ℝ) else 0) := by
    intro x
    by_cases hb : bucket x = 2
    · have h := (score_difference_bounds (obs x)).1
      have h' : (-1 : ℝ) ≤ scoreDifference (obs x) := by exact_mod_cast h
      simpa [indicator,hb] using h'
    · simp [indicator,hb]
  have htailLower : -(t*r^6) ≤ ∑ x, μ.mass x*(if bucket x = 2 then
      (scoreDifference (obs x) : ℝ) else 0) := by
    rw [← htail]
    have hh := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset Ω)) =>
      mul_le_mul_of_nonneg_left (hpoint x) (μ.nonneg x))
    simpa only [mul_neg,Finset.sum_neg_distrib,eventMass] using hh
  have hsplit : (∑ x, μ.mass x*(scoreDifference (obs x) : ℝ)) =
      (∑ x, μ.mass x*(if bucket x = 0 then (scoreDifference (obs x) : ℝ) else 0)) +
      (∑ x, μ.mass x*(if bucket x = 1 then (scoreDifference (obs x) : ℝ) else 0)) +
      (∑ x, μ.mass x*(if bucket x = 2 then (scoreDifference (obs x) : ℝ) else 0)) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    generalize hb : bucket x = b
    fin_cases b <;> simp
  rw [hsplit,hpartial,hsix]
  have hid := six_tail_identity t r
  linarith

end FastMulRFS.Counterexample
