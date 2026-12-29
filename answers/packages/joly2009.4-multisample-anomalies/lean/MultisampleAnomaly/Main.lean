import MultisampleAnomaly.Defs
import MultisampleAnomaly.Polynomial

/-! Complete source-reviewed proof draft. Lean has not been compiled. -/
namespace MultisampleAnomaly

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- All score polynomials are generated from labeled merger histories. -/
theorem generated_polynomials :
    samePoly (scorePoly oneSample .ab) oneAB ∧
    samePoly (scorePoly oneSample .bc) oneWrong ∧
    samePoly (scorePoly oneSample .ac) oneWrong ∧
    samePoly (scorePoly twoSample .ab) twoAB ∧
    samePoly (scorePoly twoSample .bc) twoBC ∧
    samePoly (scorePoly twoSample .ac) twoAC ∧
    samePoly (totalWeight oneSample) [([],1)] ∧
    samePoly (totalWeight twoSample) [([],1)] := by
  decide +kernel

theorem one_sample_scores (a x : ℝ) :
    score oneSample a x .ab = 2*x/3 ∧
    score oneSample a x .bc = 1-x/3 ∧
    score oneSample a x .ac = 1-x/3 := by
  rcases generated_polynomials with ⟨h₁,h₂,h₃,_,_,_,_,_⟩
  simp only [score, samePoly_sound h₁, samePoly_sound h₂, samePoly_sound h₃]
  refine ⟨?_,?_,?_⟩ <;> norm_num [peval, monomial, oneAB, oneWrong, parameters]
  <;> ring

theorem two_sample_scores (a x : ℝ) :
    score twoSample a x .ab = 2*x/3 + a*(x/3+x^3/6) ∧
    score twoSample a x .bc = 1-x/3 + a*(x/6-x^3/18) ∧
    score twoSample a x .ac = 1-x/3 + a*(2/3-x/6) := by
  rcases generated_polynomials with ⟨_,_,_,h₁,h₂,h₃,_,_⟩
  simp only [score, samePoly_sound h₁, samePoly_sound h₂, samePoly_sound h₃]
  refine ⟨?_,?_,?_⟩ <;> norm_num [peval, monomial, twoAB, twoBC, twoAC, parameters]
  <;> ring

theorem exact_contrasts (a x : ℝ) :
    score twoSample a x .ab - score twoSample a x .bc = gap a x ∧
    score twoSample a x .ac - score twoSample a x .ab =
      (1-x)*(1+a*(x^2+x+4)/6) := by
  rcases two_sample_scores a x with ⟨h₁,h₂,h₃⟩
  rw [h₁,h₂,h₃]
  constructor
  · unfold gap; ring
  · ring

theorem third_candidate_excluded (a x : ℝ) (ha : 0 ≤ a)
    (hx : 0 < x ∧ x < 1) : score twoSample a x .ab < score twoSample a x .ac := by
  have hx₀ : 0 ≤ x := hx.1.le
  have h := (exact_contrasts a x).2
  have hpos : 0 < (1-x)*(1+a*(x^2+x+4)/6) :=
    mul_pos (sub_pos.mpr hx.2) (by positivity)
  linarith

theorem one_sample_consistent (a x : ℝ) (hx : x < 1) :
    UniqueMinimum oneSample a x .ab := by
  rcases one_sample_scores a x with ⟨h₁,h₂,h₃⟩
  intro t ht
  cases t with
  | ab => exact (ht rfl).elim
  | bc => rw [h₁,h₂]; linarith
  | ac => rw [h₁,h₃]; linarith

/-- Complete strict anomaly zone for all three candidate species topologies. -/
theorem two_sample_anomaly_iff (a x : ℝ) (ha : 0 ≤ a)
    (hx : 0 < x ∧ x < 1) :
    StrictAnomaly twoSample a x ↔ 0 < gap a x := by
  have hg := (exact_contrasts a x).1
  have ht := third_candidate_excluded a x ha hx
  constructor
  · rintro ⟨t, h⟩
    cases t with
    | ab => exact (lt_irrefl _ h).elim
    | bc => linarith
    | ac => linarith
  · intro h
    exact ⟨.bc, by linarith⟩

theorem phase_classification (a x : ℝ) (ha : 0 ≤ a)
    (hx : 0 < x ∧ x < 1) :
    (0 < gap a x → UniqueMinimum twoSample a x .bc) ∧
    (gap a x < 0 → UniqueMinimum twoSample a x .ab) ∧
    (gap a x = 0 →
      score twoSample a x .ab = score twoSample a x .bc ∧
      score twoSample a x .ab < score twoSample a x .ac) := by
  have hg := (exact_contrasts a x).1
  have ht := third_candidate_excluded a x ha hx
  refine ⟨?_,?_,?_⟩
  · intro h t hne
    cases t with
    | ab => linarith
    | bc => exact (hne rfl).elim
    | ac => linarith
  · intro h t hne
    cases t with
    | ab => exact (hne rfl).elim
    | bc => linarith
    | ac => exact ht
  · intro h
    exact ⟨by linarith, ht⟩

theorem threshold_inequality (a x : ℝ) (hx : 0 < x) :
    0 < gap a x ↔ 18*(1-x)/(x*(3+4*x^2)) < a := by
  have hd : 0 < x*(3+4*x^2) := mul_pos hx (by positivity)
  rw [div_lt_iff₀ hd]
  unfold gap
  constructor <;> intro h <;> nlinarith only [h]

theorem gap_strictMono (a : ℝ) (ha : 0 ≤ a) :
    StrictMonoOn (gap a) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx₀ : 0 ≤ x := hx
  have hy₀ : 0 ≤ y := hy
  have hfac : 0 < 1+a/6+(2*a/9)*(y^2+y*x+x^2) := by
    have hprod : 0 ≤ y*x := mul_nonneg hy₀ hx₀
    positivity
  have hid : gap a y - gap a x =
      (y-x)*(1+a/6+(2*a/9)*(y^2+y*x+x^2)) := by
    unfold gap
    ring
  have hpos := mul_pos (sub_pos.mpr hxy) hfac
  linarith

/-- Every finite positive terminal length has one two-copy critical interval. -/
theorem unique_two_copy_threshold (a : ℝ) (ha : 0 < a) :
    ∃! r : ℝ, 0 < r ∧ r < 1 ∧ gap a r = 0 := by
  have hzero : gap a 0 = -1 := by norm_num [gap]
  have hone : gap a 1 = 7*a/18 := by unfold gap; ring
  have hcont : ContinuousOn (gap a) (Set.Icc 0 1) := by
    unfold gap
    fun_prop
  have hbetween : (0 : ℝ) ∈ Set.Icc (gap a 0) (gap a 1) := by
    rw [hzero, hone]
    constructor
    · norm_num
    · positivity
  obtain ⟨r, hr, hgr⟩ :=
    (intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hcont) hbetween
  have hr₀ : 0 < r := by
    by_contra h
    have he : r = 0 := by linarith [hr.1]
    rw [he, hzero] at hgr
    norm_num at hgr
  have hr₁ : r < 1 := by
    by_contra h
    have he : r = 1 := by linarith [hr.2]
    rw [he, hone] at hgr
    nlinarith
  refine ⟨r, ⟨hr₀,hr₁,hgr⟩, ?_⟩
  intro y hy
  apply (gap_strictMono a ha.le).injOn hy.1.le hr.1
  exact hy.2.2.trans hgr.symm

/-- More survival of the extra A lineage strictly enlarges the gap. -/
theorem gap_increases_with_survival (a b x : ℝ) (hab : a < b) (hx : 0 < x) :
    gap a x < gap b x := by
  have hba : 0 < b-a := sub_pos.mpr hab
  have h : 0 < (b-a)*x*(3+4*x^2)/18 := by positivity
  have hid : gap b x - gap a x = (b-a)*x*(3+4*x^2)/18 := by
    unfold gap
    ring
  linarith

theorem rational_witness :
    UniqueMinimum oneSample (1/2) (9/10) .ab ∧
    UniqueMinimum twoSample (1/2) (9/10) .bc ∧
    score twoSample (1/2) (9/10) .ab = 3243/4000 ∧
    score twoSample (1/2) (9/10) .bc = 3019/4000 ∧
    score twoSample (1/2) (9/10) .ac = 23/24 ∧
    gap (1/2) (9/10) = 7/125 := by
  have hs := two_sample_scores (1/2) (9/10)
  have hp := (phase_classification (1/2) (9/10) (by norm_num)
    ⟨by norm_num, by norm_num⟩).1 (by norm_num [gap])
  refine ⟨one_sample_consistent _ _ (by norm_num), hp, ?_, ?_, ?_, ?_⟩
  · norm_num at hs ⊢; exact hs.1
  · norm_num at hs ⊢; exact hs.2.1
  · norm_num at hs ⊢; exact hs.2.2
  · norm_num [gap]

end MultisampleAnomaly
